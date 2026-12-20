/* Musik-Player – lokale Musik, Hintergrundwiedergabe, Sleep-Timer */
{
const $ = id => document.getElementById(id);
const A = $('audio');
const coll = new Intl.Collator('de', { numeric: true, sensitivity: 'base' });
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const fmt = s => { s = Math.max(0, Math.floor(s || 0)); const h = Math.floor(s / 3600), m = Math.floor(s / 60) % 60, x = String(s % 60).padStart(2, '0'); return h ? `${h}:${String(m).padStart(2, '0')}:${x}` : `${m}:${x}`; };
const fmt2 = s => { const t = fmt(s); return /^\d:/.test(t) && t.length === 4 ? '0' + t : t; };
const MODES = { all: ['Liste wiederholen', 'i-repeat'], one: ['Titel wiederholen', 'i-repeat1'], shuffle: ['Zufallswiedergabe', 'i-shuffle'] };

let tracks = [];
const byId = new Map();
let st = { queue: [], orig: [], idx: -1, mode: 'all' };
let tab = 'songs', sub = null, shown = [], groups = [];
const urls = new Map();
let curUrl = null, dragging = false, lastSave = 0;
const timer = { end: 0, eot: false };

/* ---------- Speicher (IndexedDB) ---------- */
let db = null;
const openDB = () => new Promise((res, rej) => {
  const r = indexedDB.open('musik-player', 1);
  r.onupgradeneeded = () => r.result.createObjectStore('tracks', { keyPath: 'id' });
  r.onsuccess = () => res(r.result);
  r.onerror = () => rej(r.error);
});
const tx = (mode, fn) => new Promise((res, rej) => {
  if (!db) return res(null);
  const t = db.transaction('tracks', mode), r = fn(t.objectStore('tracks'));
  t.oncomplete = () => res(r && r.result);
  t.onerror = () => rej(t.error);
  t.onabort = () => rej(t.error);
});
const dbPut = o => tx('readwrite', s => s.put(o));
const dbDel = id => tx('readwrite', s => s.delete(id));

/* ---------- Tags lesen (ID3, FLAC, MP4) ---------- */
const latin1 = b => new TextDecoder('latin1').decode(b);
const utf8 = b => new TextDecoder('utf-8').decode(b);
function decText(enc, b) {
  if (enc === 0) return latin1(b);
  if (enc === 3) return utf8(b);
  let le = enc === 1, o = 0;
  if (b[0] === 0xFE && b[1] === 0xFF) { le = false; o = 2; } else if (b[0] === 0xFF && b[1] === 0xFE) { le = true; o = 2; }
  return new TextDecoder(le ? 'utf-16le' : 'utf-16be').decode(b.subarray(o));
}
const firstVal = s => (s.split('\0').find(x => x.trim()) || '').trim();
const syncsafe = (b, o) => (b[o] & 127) << 21 | (b[o + 1] & 127) << 14 | (b[o + 2] & 127) << 7 | (b[o + 3] & 127);
const u32 = (b, o) => (b[o] << 24 | b[o + 1] << 16 | b[o + 2] << 8 | b[o + 3]) >>> 0;
function unsync(b) {
  const out = new Uint8Array(b.length); let j = 0;
  for (let i = 0; i < b.length; i++) { out[j++] = b[i]; if (b[i] === 0xFF && b[i + 1] === 0) i++; }
  return out.subarray(0, j);
}
function picFromFrame(d, v2) {
  const enc = d[0]; let o = 1, mime;
  if (v2) { mime = 'image/' + latin1(d.subarray(1, 4)).toLowerCase().replace('jpg', 'jpeg'); o = 4; }
  else { while (o < d.length && d[o]) o++; mime = latin1(d.subarray(1, o)) || 'image/jpeg'; o++; }
  const type = d[o++];
  if (enc === 1 || enc === 2) { while (o + 1 < d.length && (d[o] || d[o + 1])) o += 2; o += 2; }
  else { while (o < d.length && d[o]) o++; o++; }
  if (!mime.includes('/')) mime = 'image/' + mime.toLowerCase();
  return { type, blob: new Blob([d.slice(o)], { type: mime }) };
}
async function readID3(file) {
  const h = new Uint8Array(await file.slice(0, 10).arrayBuffer());
  if (!(h[0] === 0x49 && h[1] === 0x44 && h[2] === 0x33)) return null;
  const ver = h[3], flags = h[5], size = syncsafe(h, 6), t = { end: 10 + size + (flags & 0x10 ? 10 : 0) };
  let b = new Uint8Array(await file.slice(10, 10 + size).arrayBuffer());
  if (flags & 0x80 && ver < 4) b = unsync(b);
  let o = 0;
  if (flags & 0x40 && ver > 2) o = ver === 4 ? syncsafe(b, 0) : u32(b, 0) + 4;
  const v2 = ver === 2, hl = v2 ? 6 : 10, idl = v2 ? 3 : 4;
  const map = v2 ? { TT2: 'title', TP1: 'artist', TAL: 'album', TRK: 'track', PIC: 'pic' } : { TIT2: 'title', TPE1: 'artist', TALB: 'album', TRCK: 'track', APIC: 'pic' };
  while (o + hl <= b.length) {
    const id = latin1(b.subarray(o, o + idl));
    if (!/^[A-Z0-9]+$/.test(id)) break;
    const fs = v2 ? (b[o + 3] << 16 | b[o + 4] << 8 | b[o + 5]) : ver === 4 ? syncsafe(b, o + 4) : u32(b, o + 4);
    if (!fs) { o += hl; continue; }
    let d = b.subarray(o + hl, o + hl + fs);
    if (ver === 4) { const ff = b[o + 9]; if (ff & 0x02) d = unsync(d); if (ff & 0x01) d = d.subarray(4); }
    const key = map[id];
    try {
      if (key === 'pic') { const p = picFromFrame(d, v2); if (!t.pic || p.type === 3) t.pic = p.blob; }
      else if (key && !t[key]) t[key] = firstVal(decText(d[0], d.subarray(1)));
    } catch (e) { /* kaputter Frame */ }
    o += hl + fs;
  }
  return t;
}
async function readFLAC(file, start) {
  const sig = latin1(new Uint8Array(await file.slice(start, start + 4).arrayBuffer()));
  if (sig !== 'fLaC') return null;
  let o = start + 4; const t = {};
  for (let k = 0; k < 128; k++) {
    const h = new Uint8Array(await file.slice(o, o + 4).arrayBuffer());
    if (h.length < 4) break;
    const last = h[0] & 0x80, type = h[0] & 0x7f, len = h[1] << 16 | h[2] << 8 | h[3];
    o += 4;
    if (type === 4 || (type === 6 && !t.pic)) {
      const b = new Uint8Array(await file.slice(o, o + len).arrayBuffer()), v = new DataView(b.buffer);
      if (type === 4) {
        let p = 4 + v.getUint32(0, true); const n = v.getUint32(p, true); p += 4;
        for (let i = 0; i < n && p < b.length; i++) {
          const l = v.getUint32(p, true); p += 4;
          const s = utf8(b.subarray(p, p + l)); p += l;
          const e = s.indexOf('='), key = s.slice(0, e).toUpperCase(), val = s.slice(e + 1).trim();
          const f = { TITLE: 'title', ARTIST: 'artist', ALBUM: 'album', TRACKNUMBER: 'track' }[key];
          if (f && !t[f]) t[f] = val;
        }
      } else {
        let p = 4; const ml = v.getUint32(p); p += 4;
        const mime = latin1(b.subarray(p, p + ml)); p += ml;
        p += 4 + v.getUint32(p) + 16;
        const L = v.getUint32(p); p += 4;
        t.pic = new Blob([b.slice(p, p + L)], { type: mime || 'image/jpeg' });
      }
    }
    o += len;
    if (last) break;
  }
  return t;
}
async function readMP4(file) {
  const b = await mp4Moov(file);
  return b ? mp4Tags(b) : null;
}
async function mp4Moov(file) {
  let o = 0;
  for (let k = 0; k < 64 && o < file.size; k++) {
    const h = new Uint8Array(await file.slice(o, o + 16).arrayBuffer());
    if (h.length < 8) break;
    let size = u32(h, 0), hl = 8; const type = latin1(h.subarray(4, 8));
    if (k === 0 && type !== 'ftyp') return null;
    if (size === 1) { size = Number(new DataView(h.buffer).getBigUint64(8)); hl = 16; } else if (size === 0) size = file.size - o;
    if (type === 'moov') {
      if (size > 64e6) return null;
      return new Uint8Array(await file.slice(o + hl, o + size).arrayBuffer());
    }
    if (size < 8) break;
    o += size;
  }
  return null;
}
function mp4Kids(b, s, e, cb) {
  let o = s;
  while (o + 8 <= e) { const z = u32(b, o); if (z < 8 || o + z > e) break; cb(latin1(b.subarray(o + 4, o + 8)), o + 8, o + z); o += z; }
}
function mp4Tags(b) {
  const t = {};
  mp4Kids(b, 0, b.length, (ty, s, e) => { if (ty !== 'udta') return;
    mp4Kids(b, s, e, (ty, s, e) => { if (ty !== 'meta') return;
      mp4Kids(b, s + 4, e, (ty, s, e) => { if (ty !== 'ilst') return;
        mp4Kids(b, s, e, (item, s, e) => {
          mp4Kids(b, s, e, (ty, s, e) => { if (ty !== 'data') return;
            const p = b.subarray(s + 8, e), dt = u32(b, s) & 0xffffff;
            const f = { '©nam': 'title', '©ART': 'artist', 'aART': 'artist2', '©alb': 'album' }[item];
            if (f && !t[f]) t[f] = utf8(p).trim();
            else if (item === 'trkn' && p.length >= 4) t.track = String(p[2] << 8 | p[3]);
            else if (item === 'covr' && !t.pic) t.pic = new Blob([p.slice()], { type: dt === 14 ? 'image/png' : 'image/jpeg' });
          });
        });
      });
    });
  });
  if (!t.artist && t.artist2) t.artist = t.artist2;
  return t;
}
async function readTags(file) {
  let t = null;
  try {
    const id3 = await readID3(file);
    t = await readFLAC(file, id3 ? id3.end : 0);
    if (!t) t = await readMP4(file);
    if (id3) t = Object.assign({}, id3, Object.fromEntries(Object.entries(t || {}).filter(([, v]) => v)));
  } catch (e) { console.warn('Tags', file.name, e); }
  return t || {};
}
async function shrink(blob, max, q = 0.86) {
  try {
    const bmp = await createImageBitmap(blob);
    const s = Math.min(1, max / Math.max(bmp.width, bmp.height));
    const c = document.createElement('canvas');
    c.width = Math.round(bmp.width * s); c.height = Math.round(bmp.height * s);
    c.getContext('2d').drawImage(bmp, 0, 0, c.width, c.height);
    bmp.close?.();
    return await new Promise(r => c.toBlob(r, 'image/jpeg', q)) || blob;
  } catch (e) { return null; }
}
// Liefert die Dauer; err = true, wenn Chrome die Datei gar nicht öffnen kann
function probeDuration(file) {
  return new Promise(res => {
    const a = new Audio(), u = URL.createObjectURL(file);
    const done = (d, err = false) => { clearTimeout(to); URL.revokeObjectURL(u); a.removeAttribute('src'); res({ d: isFinite(d) ? d : 0, err }); };
    const to = setTimeout(() => done(0), 5000);
    a.preload = 'metadata';
    a.onloadedmetadata = () => done(a.duration);
    a.onerror = () => done(0, true);
    a.src = u;
  });
}
// Formate, die Chrome nicht abspielen kann, schon beim Import erkennen
const ASF_GUID = [0x30, 0x26, 0xB2, 0x75, 0x8E, 0x66, 0xCF, 0x11];
async function mp4Codecs(file) {
  const b = await mp4Moov(file);
  if (!b) return [];
  const out = [];
  for (let i = 4; i + 20 <= b.length; i++) {
    if (b[i] === 0x73 && b[i + 1] === 0x74 && b[i + 2] === 0x73 && b[i + 3] === 0x64) out.push(latin1(b.subarray(i + 16, i + 20)));   // 'stsd' → erster Eintrag
  }
  return out;
}
async function pruefeFormat(f) {
  const ext = (f.name.split('.').pop() || '').toLowerCase();
  const h = new Uint8Array(await f.slice(0, 16).arrayBuffer());
  if (ext === 'wma' || ext === 'asf' || /ms-wma|ms-asf/i.test(f.type) || ASF_GUID.every((x, i) => h[i] === x)) return 'WMA (Windows Media) – spielt Chrome nicht ab';
  if (latin1(h.subarray(4, 8)) === 'ftyp') {
    const c = await mp4Codecs(f);
    if (c.includes('alac')) return 'Apple Lossless (ALAC) – spielt Chrome nicht ab';
    if (ext === 'm4p' || c.some(x => x === 'drms' || x === 'drmi' || x === 'enca')) return 'Kopiergeschützt (DRM) – lässt sich nicht abspielen';
  }
  return '';
}
const istVoll = e => !!e && (e.name === 'QuotaExceededError' || /quota|no space|disk.*full/i.test(e.message || ''));
const mb = n => (n / 1048576).toLocaleString('de-DE', { maximumFractionDigits: n < 1048576 * 10 ? 1 : 0 }) + ' MB';
// Kleine Ja/Nein-Abfrage als Sheet
function frage(html, ja, nein = 'Abbrechen') {
  return new Promise(res => {
    openSheet(`${html}<div class="seg" style="padding-top:8px"><button data-a="nein">${nein}</button><button data-a="ja" class="on">${ja}</button></div>`, a => { closeSheet(); res(a === 'ja'); });
    $('shade').onclick = () => { closeSheet(); res(false); $('shade').onclick = closeSheet; };
  });
}

/* ---------- Import ---------- */
async function importFiles(files) {
  files = [...files].filter(f => /^audio\//.test(f.type) || /\.(mp3|flac|m4a|m4p|aac|ogg|oga|opus|wav|wma)$/i.test(f.name));
  if (!files.length) return toast('Keine Musikdateien gefunden');
  try { await navigator.storage?.persist?.(); } catch (e) {}
  const fid = f => `${f.name}|${f.size}|${f.lastModified}`;

  // Vorab: passt das überhaupt in den Speicher?
  const neu = files.filter(f => !byId.has(fid(f))), bedarf = neu.reduce((n, f) => n + f.size, 0);
  try {
    const e = await navigator.storage.estimate(), frei = e.quota - e.usage;
    if (bedarf > frei * 0.95 && !(await frage(`<div class="sh"><h3>Speicher wird knapp</h3></div><p class="note" style="text-align:left">Die ${neu.length} neuen Dateien brauchen ca. <b>${mb(bedarf)}</b>, im Speicher der App sind aber nur noch ca. <b>${mb(Math.max(0, frei))}</b> frei. Wahrscheinlich passt nur ein Teil hinein.<br><br>Mach auf dem Handy Platz oder entferne Titel aus der App. Du kannst es auch trotzdem versuchen, dann importiert der Player, so viel reinpasst.</p>`, 'Trotzdem versuchen'))) return;
  } catch (e) {}

  $('importBox').hidden = false;
  let added = 0, skipped = 0, voll = false;
  const abgelehnt = [];
  for (let i = 0; i < files.length; i++) {
    const f = files[i];
    $('importTxt').textContent = `Importiere ${i + 1} von ${files.length}: ${f.name}`;
    $('importBar').style.width = (i / files.length * 100) + '%';
    const id = fid(f);
    if (byId.has(id)) { skipped++; continue; }
    try {
      const grund = await pruefeFormat(f);
      if (grund) { abgelehnt.push({ name: f.name, grund }); continue; }
      const probe = await probeDuration(f);
      if (probe.err) { abgelehnt.push({ name: f.name, grund: 'Format oder Datei wird nicht unterstützt (evtl. beschädigt)' }); continue; }
      const tg = await readTags(f);
      let title = tg.title, artist = tg.artist;
      if (!title) {
        const base = f.name.replace(/\.[^.]+$/, '').replace(/_/g, ' ').trim();
        const m = base.match(/^(?:\d{1,3}[\s.\-]+)?(.+?)\s+-\s+(.+)$/);
        if (m && !artist) { artist = m[1]; title = m[2]; } else title = base.replace(/^\d{1,3}[\s.\-]+/, '') || base;
      }
      const t = {
        id, title, artist: artist || 'Unbekannter Interpret', album: tg.album || 'Unbekanntes Album',
        track: parseInt(tg.track) || 0, fav: false, added: Date.now(),
        duration: probe.d, file: f, name: f.name, size: f.size, type: f.type,
        cover: tg.pic ? await shrink(tg.pic, 720) : null, thumb: tg.pic ? await shrink(tg.pic, 144, 0.8) : null,
      };
      // Datei als Blob kopieren, damit sie auch nach Neustart verfügbar bleibt
      await dbPut(t);
      tracks.push(t); byId.set(id, t); added++;
    } catch (e) {
      console.warn(e);
      if (istVoll(e)) { voll = true; break; }        // weitere Dateien würden auch scheitern
      abgelehnt.push({ name: f.name, grund: 'Konnte nicht gelesen werden' });
    }
  }
  $('importBar').style.width = '100%';
  setTimeout(() => { $('importBox').hidden = true; }, 400);
  sortTracks(); render();
  const rest = voll ? files.length - added - skipped - abgelehnt.length : 0;
  if (!voll && !abgelehnt.length) return toast(`${added} Titel hinzugefügt${skipped ? `, ${skipped} schon vorhanden` : ''}`);
  // Ausführliche Meldung
  openSheet(`<div class="sh"><h3>Import ${voll ? 'abgebrochen' : 'fertig'} <small>· ${added} Titel hinzugefügt${skipped ? `, ${skipped} schon vorhanden` : ''}</small></h3></div>
    ${voll ? `<div class="warnbox"><b>Speicher voll.</b> ${rest} Titel konnte${rest === 1 ? '' : 'n'} nicht mehr gespeichert werden. Mach auf dem Handy Platz oder entferne Titel aus der App (beim Titel ⋮ → „Aus der App entfernen“). Wähl die Dateien dann einfach noch einmal aus, schon vorhandene überspringt der Player.</div>` : ''}
    ${abgelehnt.length ? `<p class="lbl">${abgelehnt.length} Datei${abgelehnt.length === 1 ? '' : 'en'} nicht importiert</p>${abgelehnt.map(x => `<div class="qrow"><div class="qt"><b>${esc(x.name)}</b><small>${esc(x.grund)}</small></div></div>`).join('')}
    <p class="note">Tipp: Wandle solche Dateien am PC in MP3 oder FLAC um, z. B. mit VLC oder Audacity.</p>` : ''}
    <div class="seg"><button data-a="ok" class="on">OK</button></div>`, () => closeSheet());
}
const sortTracks = () => tracks.sort((a, b) => coll.compare(a.title, b.title));

/* ---------- Cover ---------- */
function ph(seed) {
  let h = 0; for (const c of String(seed)) h = (h * 31 + c.charCodeAt(0)) >>> 0;
  h %= 360;
  return 'data:image/svg+xml,' + encodeURIComponent(`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 100"><defs><linearGradient id="g" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="hsl(${h},55%,60%)"/><stop offset="1" stop-color="hsl(${(h + 40) % 360},60%,36%)"/></linearGradient></defs><rect width="100" height="100" fill="url(#g)"/><g fill="none" stroke="rgba(255,255,255,.85)" stroke-width="3.5" stroke-linecap="round" stroke-linejoin="round"><path d="M42 66V36l24-5v28"/></g><circle cx="36" cy="66" r="6.5" fill="rgba(255,255,255,.85)"/><circle cx="60" cy="59" r="6.5" fill="rgba(255,255,255,.85)"/></svg>`);
}
function img(t, big) {
  if (!t) return ph('');
  const b = big ? (t.cover || t.thumb) : (t.thumb || t.cover);
  if (!b) return ph(t.album + t.artist);
  const k = (big ? 'c:' : 't:') + t.id;
  if (!urls.has(k)) urls.set(k, URL.createObjectURL(b));
  return urls.get(k);
}
function dropUrls(id) { for (const k of ['c:' + id, 't:' + id]) if (urls.has(k)) { URL.revokeObjectURL(urls.get(k)); urls.delete(k); } }

/* ---------- Playlists ---------- */
// Eine Playlist speichert nur Verweise (IDs) auf Titel, die Musik liegt nicht doppelt im Speicher
let lists = [];
function loadLists() {
  try { lists = JSON.parse(localStorage.getItem('mp-lists') || '[]').filter(l => l && l.id && typeof l.name === 'string' && Array.isArray(l.ids)); } catch (e) { lists = []; }
}
const saveLists = () => { try { localStorage.setItem('mp-lists', JSON.stringify(lists)); } catch (e) { toast('Playlists konnten nicht gespeichert werden'); } };
const plById = id => lists.find(l => l.id === id);
const plTracks = l => l.ids.map(id => byId.get(id)).filter(Boolean);
function newList(name) {
  const l = { id: 'pl' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6), name, ids: [] };
  lists.push(l); lists.sort((a, b) => coll.compare(a.name, b.name)); saveLists();
  return l;
}
function addToList(l, ids) {
  const neu = [...new Set(ids)].filter(id => !l.ids.includes(id));
  l.ids.push(...neu); saveLists();
  toast(neu.length ? `${neu.length} Titel zu „${l.name}“ hinzugefügt` : `Schon in „${l.name}“`);
}
function plThumb(l) {
  const ts = plTracks(l), mit = [...new Map(ts.filter(t => t.thumb || t.cover).map(t => [t.album, t])).values()];
  if (mit.length >= 4) return `<span class="th mosaic">${mit.slice(0, 4).map(t => `<img loading="lazy" src="${img(t)}" alt="">`).join('')}</span>`;
  return `<img class="th" loading="lazy" src="${ts[0] ? img(ts[0]) : ph(l.name)}" alt="">`;
}

/* ---------- Bibliothek ---------- */
const cur = () => byId.get(st.queue[st.idx]);
function songsHTML(list, withNo, drag, leer) {
  shown = list.map(t => t.id);
  if (!list.length) return `<p class="note">${leer || (tab === 'favs' && !sub ? 'Noch keine Favoriten. Tippe im Player auf das Herz.' : 'Nichts gefunden.')}</p>`;
  const tot = list.reduce((s, t) => s + (t.duration || 0), 0);
  return `<div class="playall"><button class="pa" data-pa="all"><span class="c"><svg><use href="#i-play"/></svg></span>Alle abspielen <small>${list.length} Titel · ${fmt(tot)}</small></button><button class="ico" data-pa="shuffle" aria-label="Zufallswiedergabe"><svg><use href="#i-shuffle"/></svg></button></div>` +
    list.map((t, i) => `<div class="row" role="button" tabindex="0" data-i="${i}"><img class="th" loading="lazy" src="${img(t)}" alt=""><span class="tx"><b>${withNo && t.track ? t.track + '. ' : ''}${esc(t.title)}</b><small>${esc(t.artist)} · ${esc(t.album)}</small></span>${t.fav ? '<svg class="fav"><use href="#i-heartf"/></svg>' : ''}<svg class="eq"><use href="#i-bars"/></svg><button class="ico" data-more="${i}" aria-label="Optionen"><svg><use href="#i-more"/></svg></button>${drag ? '<span class="drag" aria-label="Zum Sortieren ziehen"><svg><use href="#i-drag"/></svg></span>' : ''}</div>`).join('');
}
function group(list, key) {
  const m = new Map();
  for (const t of list) { const k = t[key]; if (!m.has(k)) m.set(k, []); m.get(k).push(t); }
  return [...m].map(([name, items]) => ({ name, items, cov: items.find(t => t.thumb) || items[0] })).sort((a, b) => coll.compare(a.name, b.name));
}
function render() {
  const q = $('q').value.trim().toLowerCase();
  const hit = t => !q || `${t.title} ${t.artist} ${t.album}`.toLowerCase().includes(q);
  $('empty').hidden = tracks.length > 0;
  $('tabs').hidden = !!sub || !tracks.length;
  $('sub').hidden = !sub;
  let h = '';
  if (!tracks.length) { shown = []; h = ''; }
  else if (sub?.type === 'pl') {
    const l = plById(sub.key);
    if (!l) { sub = null; return render(); }
    const list = plTracks(l), tot = list.reduce((s, t) => s + (t.duration || 0), 0);
    $('subTitle').textContent = l.name;
    $('subInfo').textContent = `Playlist · ${list.length} Titel${list.length ? ' · ' + fmt(tot) : ''}`;
    h = songsHTML(list, false, list.length > 1, 'Die Playlist ist noch leer.') + `<button class="addrow" data-pladd><svg><use href="#i-plus"/></svg>Titel hinzufügen</button>`;
  }
  else if (sub) {
    const list = tracks.filter(t => t[sub.type] === sub.key);
    if (sub.type === 'album') list.sort((a, b) => (a.track || 999) - (b.track || 999) || coll.compare(a.title, b.title));
    $('subTitle').textContent = sub.key;
    $('subInfo').textContent = sub.type === 'album' ? `Album · ${list[0]?.artist || ''}` : `Interpret · ${list.length} Titel`;
    h = songsHTML(list, sub.type === 'album');
  } else if (tab === 'songs') h = songsHTML(tracks.filter(hit));
  else if (tab === 'lists') {
    shown = [];
    h = (q ? '' : `<div class="row newpl" role="button" tabindex="0" data-newpl><span class="th"><svg><use href="#i-plus"/></svg></span><span class="tx"><b>Neue Playlist</b><small>z. B. Autofahrt, Wandern, Kinderlieder</small></span></div>`) +
      (lists.filter(l => !q || l.name.toLowerCase().includes(q)).map(l => { const n = plTracks(l); return `<div class="row" role="button" tabindex="0" data-pl="${esc(l.id)}">${plThumb(l)}<span class="tx"><b>${esc(l.name)}</b><small>${n.length} Titel${n.length ? ' · ' + fmt(n.reduce((s, t) => s + (t.duration || 0), 0)) : ''}</small></span></div>`; }).join('') || (q ? '<p class="note">Nichts gefunden.</p>' : ''));
  }
  else if (tab === 'favs') h = songsHTML(tracks.filter(t => t.fav && hit(t)));
  else if (tab === 'artists') {
    groups = group(tracks, 'artist').filter(g => !q || g.name.toLowerCase().includes(q));
    h = groups.length ? groups.map((g, i) => `<div class="row" role="button" tabindex="0" data-g="${i}"><img class="th round" loading="lazy" src="${img(g.cov)}" alt=""><span class="tx"><b>${esc(g.name)}</b><small>${g.items.length} Titel</small></span></div>`).join('') : '<p class="note">Nichts gefunden.</p>';
  } else {
    groups = group(tracks, 'album').filter(g => !q || `${g.name} ${g.cov.artist}`.toLowerCase().includes(q));
    h = groups.length ? `<div class="grid">${groups.map((g, i) => `<button class="card" data-g="${i}"><img loading="lazy" src="${img(g.cov)}" alt=""><b>${esc(g.name)}</b><small>${esc(g.cov.artist)} · ${g.items.length} Titel</small></button>`).join('')}</div>` : '<p class="note">Nichts gefunden.</p>';
  }
  $('list').innerHTML = h;
  markCur();
}
function markCur() {
  const id = st.queue[st.idx];
  document.querySelectorAll('#list .row[data-i]').forEach(r => r.classList.toggle('cur', shown[r.dataset.i] === id));
}
function openGroup(type, key) { sub = { type, key }; render(); scrollTo(0, 0); }

/* ---------- Wiedergabe ---------- */
function shuffled(ids, first) {
  const a = ids.filter(x => x !== first);
  for (let i = a.length - 1; i > 0; i--) { const j = Math.random() * (i + 1) | 0; [a[i], a[j]] = [a[j], a[i]]; }
  return first ? [first, ...a] : a;
}
function playList(ids, i, shuffle) {
  if (!ids.length) return;
  if (shuffle) { st.mode = 'shuffle'; i = Math.random() * ids.length | 0; }
  st.orig = ids.slice();
  if (st.mode === 'shuffle') { st.queue = shuffled(ids, ids[i]); st.idx = 0; }
  else { st.queue = ids.slice(); st.idx = i; }
  load(true);
  updMode();
}
let wantPlay = false, fehlerFolge = 0;   // soll gerade Musik laufen? / wie viele Titel hintereinander kaputt?
function load(autoplay, pos = 0) {
  const t = cur();
  if (!t) return;
  wantPlay = !!autoplay;
  if (curUrl) URL.revokeObjectURL(curUrl);
  curUrl = URL.createObjectURL(t.file);
  A.src = curUrl;
  if (pos) A.addEventListener('loadedmetadata', () => { try { A.currentTime = pos; } catch (e) {} }, { once: true });
  if (autoplay) play();
  updNow();
  save(true);
}
function play() {
  if (!cur()) return;
  wantPlay = true;
  A.play().catch(e => { if (e.name === 'NotAllowedError') toast('Zum Abspielen bitte noch einmal tippen'); /* Dateifehler übernimmt der error-Handler */ });
}
const pause = () => { wantPlay = false; A.pause(); };
const toggle = () => A.paused ? play() : pause();
function next(auto) {
  if (!st.queue.length) return;
  if (auto && st.mode === 'one') { A.currentTime = 0; return play(); }
  st.idx = (st.idx + 1) % st.queue.length;
  load(true);
}
function prev() {
  if (!st.queue.length) return;
  if (A.currentTime > 3) { A.currentTime = 0; return; }
  st.idx = (st.idx - 1 + st.queue.length) % st.queue.length;
  load(true);
}
function cycleMode() {
  const order = ['all', 'one', 'shuffle'];
  const m = order[(order.indexOf(st.mode) + 1) % 3], id = st.queue[st.idx];
  if (m === 'shuffle') { st.queue = shuffled(st.orig.length ? st.orig : st.queue, id); st.idx = id ? 0 : -1; }
  else if (st.mode === 'shuffle' && st.orig.length) { st.queue = st.orig.slice(); st.idx = Math.max(0, st.queue.indexOf(id)); }
  st.mode = m;
  updMode(); save(true);
  toast(MODES[m][0]);
}
function updMode() { $('bMode').innerHTML = `<svg><use href="#${MODES[st.mode][1]}"/></svg>`; $('bMode').setAttribute('aria-label', MODES[st.mode][0]); }
function updNow() {
  const t = cur();
  $('mini').hidden = !t;
  if (!t) { $('player').hidden = true; return; }
  const big = img(t, true);
  $('mCover').src = img(t); $('mTitle').textContent = t.title; $('mArtist').textContent = t.artist;
  $('pCover').src = big; $('pBg').style.backgroundImage = `url("${big}")`;
  tint(big);
  $('pTitle').textContent = t.title; $('pArtist').textContent = `${t.artist} · ${t.album}`;
  $('pSource').textContent = `${st.idx + 1} / ${st.queue.length}`;
  updFav(); markCur();
  document.title = `${t.title} – ${t.artist}`;
  if ('mediaSession' in navigator) {
    try {
      navigator.mediaSession.metadata = new MediaMetadata({ title: t.title, artist: t.artist, album: t.album, artwork: [{ src: big, sizes: '512x512', type: t.cover ? 'image/jpeg' : 'image/svg+xml' }] });
    } catch (e) {}
  }
}
function tint(src) {
  const im = new Image();
  im.onload = () => {
    try {
      const c = document.createElement('canvas'); c.width = c.height = 12;
      const x = c.getContext('2d'); x.drawImage(im, 0, 0, 12, 12);
      const d = x.getImageData(0, 0, 12, 12).data; let r = 0, g = 0, b = 0;
      for (let i = 0; i < d.length; i += 4) { r += d[i]; g += d[i + 1]; b += d[i + 2]; }
      const n = d.length / 4, k = 0.55;
      $('player').style.setProperty('--tint', `rgb(${r / n * k | 0},${g / n * k | 0},${b / n * k | 0})`);
    } catch (e) {}
  };
  im.src = src;
}
function updFav() { const t = cur(); const on = !!t?.fav; $('pFav').innerHTML = `<svg><use href="#${on ? 'i-heartf-c' : 'i-heart-c'}"/></svg>`; $('pFav').classList.toggle('on', on); }
function updPlay() {
  const p = !A.paused;
  $('bPlay').querySelector('.pi').innerHTML = `<use href="#${p ? 'i-pause' : 'i-play'}"/>`;
  $('bPlay').classList.toggle('on', p);
  $('mPlay').querySelector('.pp').innerHTML = `<use href="#${p ? 'i-pause' : 'i-play'}"/>`;
  $('bPlay').setAttribute('aria-label', p ? 'Pause' : 'Abspielen');
  $('mini').classList.toggle('playing', p);
  if ('mediaSession' in navigator) navigator.mediaSession.playbackState = p ? 'playing' : 'paused';
}
function updTime() {
  const d = A.duration || cur()?.duration || 0, c = A.currentTime || 0, p = d ? c / d : 0;
  if (!dragging) { $('seek').value = Math.round(p * 1000); $('seek').style.setProperty('--p', p * 100 + '%'); $('tCur').textContent = fmt2(c); }
  $('tDur').textContent = fmt2(d);
  $('mRing').style.strokeDashoffset = 113.1 * (1 - p);
}
function posState() {
  try { if (A.duration && isFinite(A.duration)) navigator.mediaSession?.setPositionState?.({ duration: A.duration, position: Math.min(A.currentTime, A.duration), playbackRate: A.playbackRate || 1 }); } catch (e) {}
}
async function toggleFav(t) {
  if (!t) return;
  t.fav = !t.fav;
  try { await dbPut(t); } catch (e) {}
  updFav(); render();
  toast(t.fav ? 'Zu Favoriten hinzugefügt' : 'Aus Favoriten entfernt');
}

/* ---------- Status merken ---------- */
function save(force) {
  const now = Date.now();
  if (!force && now - lastSave < 4000) return;
  lastSave = now;
  try { localStorage.setItem('mp-state', JSON.stringify({ queue: st.queue, orig: st.orig, idx: st.idx, mode: st.mode, pos: A.currentTime || 0 })); } catch (e) {}
}
function restore() {
  let s; try { s = JSON.parse(localStorage.getItem('mp-state') || 'null'); } catch (e) {}
  if (!s) return;
  const id = s.queue?.[s.idx];
  st.mode = MODES[s.mode] ? s.mode : 'all';
  st.queue = (s.queue || []).filter(x => byId.has(x));
  st.orig = (s.orig || []).filter(x => byId.has(x));
  st.idx = st.queue.indexOf(id);
  updMode();
  if (st.idx >= 0) load(false, s.pos);
}

/* ---------- Sleep-Timer ---------- */
function setTimer(min) {
  timer.end = min ? Date.now() + min * 60000 : 0; timer.eot = false; A.volume = 1;
  tick(); if (min) toast(`Sleep-Timer: ${min} Min.`); else toast('Sleep-Timer aus');
}
function tick() {
  let txt = '';
  if (timer.end) {
    const left = timer.end - Date.now();
    if (left <= 0) {
      timer.end = 0; pause(); A.volume = 1;
      toast('Sleep-Timer: Wiedergabe gestoppt');
    } else {
      if (left < 20000 && !A.paused) A.volume = Math.max(0, Math.min(1, left / 20000));
      txt = fmt(left / 1000);
    }
  } else if (timer.eot) txt = 'Titelende';
  $('pTimerTxt').textContent = txt;
  $('pTimer').classList.toggle('on', !!txt);
}
setInterval(tick, 1000);

/* ---------- Sheets ---------- */
let sheetFn = null;
function openSheet(html, fn) {
  $('sheetBody').innerHTML = html; sheetFn = fn;
  $('sheet').hidden = $('shade').hidden = false;
}
function closeSheet() { $('sheet').hidden = $('shade').hidden = true; sheetFn = null; }
$('shade').onclick = closeSheet;
$('sheetBody').onclick = e => { const b = e.target.closest('[data-a]'); if (b && sheetFn) sheetFn(b.dataset.a, b, e); };
const opt = (a, icon, label, cls = '') => `<button class="opt ${cls}" data-a="${a}"><svg><use href="#${icon}"/></svg>${label}</button>`;

function timerSheet() {
  const left = timer.end ? fmt((timer.end - Date.now()) / 1000) : timer.eot ? 'nach diesem Titel' : '';
  openSheet(`<div class="sh"><h3>Sleep-Timer ${left ? `<small>· läuft, ${left}</small>` : ''}</h3></div>
    <div class="chips">${[15, 30, 45, 60, 90].map(m => `<button data-a="m${m}">${m} Min.</button>`).join('')}<button data-a="eot" class="${timer.eot ? 'on' : ''}">Ende des Titels</button></div>
    <div class="custom"><input id="tMin" type="number" inputmode="numeric" min="1" max="600" placeholder="Min." aria-label="Eigene Minuten"><button class="pill ghost" data-a="custom">Eigene Zeit starten</button></div>
    ${timer.end || timer.eot ? opt('off', 'i-x', 'Timer ausschalten', 'danger') : ''}
    <p class="note">Die letzten 20 Sekunden wird die Musik sanft leiser.</p>`, a => {
    if (a[0] === 'm') setTimer(+a.slice(1));
    else if (a === 'eot') { timer.end = 0; timer.eot = true; A.volume = 1; tick(); toast('Stoppt nach diesem Titel'); }
    else if (a === 'custom') { const v = parseInt($('tMin').value); if (!(v > 0)) return $('tMin').focus(); setTimer(Math.min(v, 600)); }
    else if (a === 'off') setTimer(0);
    closeSheet();
  });
}
function infoSheet(t) {
  const ext = (t.name.split('.').pop() || '').toUpperCase();
  openSheet(`<div class="sh"><h3>Titelinfo</h3></div><dl class="kv">
    <dt>Titel</dt><dd>${esc(t.title)}</dd><dt>Interpret</dt><dd>${esc(t.artist)}</dd><dt>Album</dt><dd>${esc(t.album)}</dd>
    ${t.track ? `<dt>Nr.</dt><dd>${t.track}</dd>` : ''}<dt>Dauer</dt><dd>${fmt(t.duration)}</dd>
    <dt>Format</dt><dd>${esc(ext)}</dd><dt>Größe</dt><dd>${(t.size / 1048576).toFixed(1).replace('.', ',')} MB</dd><dt>Datei</dt><dd>${esc(t.name)}</dd></dl>`, () => {});
}
function trackSheet(t, fromPlayer) {
  let confirmDel = false;
  const inPl = !fromPlayer && sub?.type === 'pl' ? plById(sub.key) : null;
  openSheet(`<div class="sh"><h3>${esc(t.title)}<br><small>${esc(t.artist)}</small></h3></div>
    ${fromPlayer ? opt('timer', 'i-timer', 'Sleep-Timer') : opt('next', 'i-play', 'Als Nächstes abspielen') + opt('queue', 'i-queue', 'Zur Warteschlange hinzufügen')}
    ${opt('fav', t.fav ? 'i-heartf' : 'i-heart', t.fav ? 'Aus Favoriten entfernen' : 'Zu Favoriten')}
    ${opt('pl', 'i-list', 'Zur Playlist hinzufügen')}${inPl ? opt('plrm', 'i-x', `Aus „${esc(inPl.name)}“ entfernen`) : ''}
    ${opt('artist', 'i-note', 'Zum Interpreten')}${opt('album', 'i-note', 'Zum Album')}
    ${opt('info', 'i-info', 'Titelinfo')}${opt('del', 'i-x', 'Aus der App entfernen', 'danger')}`, async (a, b) => {
    if (a === 'next' || a === 'queue') {
      if (!cur()) { playList([t.id], 0); closeSheet(); return; }
      const at = a === 'next' ? st.idx + 1 : st.queue.length;
      st.queue.splice(at, 0, t.id);
      const oi = st.orig.indexOf(st.queue[st.idx]);
      st.orig.splice(a === 'next' && oi >= 0 ? oi + 1 : st.orig.length, 0, t.id);
      save(true); updNow();
      toast(a === 'next' ? 'Wird als Nächstes gespielt' : 'Zur Warteschlange hinzugefügt');
    } else if (a === 'fav') toggleFav(t);
    else if (a === 'pl') return pickListSheet([t.id]);
    else if (a === 'plrm') { inPl.ids = inPl.ids.filter(x => x !== t.id); saveLists(); render(); toast('Aus der Playlist entfernt'); }
    else if (a === 'artist' || a === 'album') { closePlayer(); openGroup(a, t[a]); }
    else if (a === 'info') return infoSheet(t);
    else if (a === 'timer') return timerSheet();
    else if (a === 'del') {
      if (!confirmDel) { confirmDel = true; b.lastChild.textContent = 'Wirklich entfernen? Nochmal tippen'; return; }
      await removeTrack(t.id); toast('Titel entfernt');
    }
    closeSheet();
  });
}
async function removeTrack(id) {
  const wasCur = st.queue[st.idx] === id;
  try { await dbDel(id); } catch (e) {}
  dropUrls(id);
  tracks = tracks.filter(t => t.id !== id); byId.delete(id);
  if (lists.some(l => l.ids.includes(id))) { lists.forEach(l => { l.ids = l.ids.filter(x => x !== id); }); saveLists(); }
  const before = st.queue.slice(0, st.idx).filter(x => x === id).length;
  st.queue = st.queue.filter(x => x !== id); st.orig = st.orig.filter(x => x !== id);
  st.idx -= before;
  if (wasCur) {
    A.pause(); A.removeAttribute('src');
    if (st.queue.length) { st.idx = Math.min(st.idx, st.queue.length - 1); load(false); } else { st.idx = -1; updNow(); closePlayer(); }
  } else updNow();
  save(true); render();
}
function queueSheet() {
  const draw = () => `<div class="sh"><h3>Warteschlange <small>· ${st.queue.length} Titel</small></h3><button class="ico" data-a="mode" aria-label="Modus wechseln"><svg><use href="#${MODES[st.mode][1]}"/></svg></button></div>
    ${st.queue.map((id, i) => { const t = byId.get(id); return t ? `<div class="qrow ${i === st.idx ? 'cur' : ''}"><button class="qt" data-a="p${i}"><b>${esc(t.title)}</b><small>${esc(t.artist)}</small></button>${i === st.idx ? '' : `<button class="ico" data-a="r${i}" aria-label="Entfernen"><svg><use href="#i-x"/></svg></button>`}</div>` : ''; }).join('')}`;
  const fn = (a) => {
    if (a === 'mode') { cycleMode(); $('sheetBody').innerHTML = draw(); return; }
    const i = +a.slice(1);
    if (a[0] === 'p') { st.idx = i; load(true); closeSheet(); }
    else { const id = st.queue[i]; st.queue.splice(i, 1); if (i < st.idx) st.idx--; const oi = st.orig.indexOf(id); if (oi >= 0) st.orig.splice(oi, 1); save(true); updNow(); $('sheetBody').innerHTML = draw(); }
  };
  openSheet(draw(), fn);
  $('sheetBody').querySelector('.qrow.cur')?.scrollIntoView({ block: 'center' });
}
function nameSheet(title, val, cb) {
  openSheet(`<div class="sh"><h3>${title}</h3></div><div class="nameq"><input id="plName" type="text" maxlength="60" placeholder="Name der Playlist" value="${esc(val || '')}" enterkeyhint="done"><button class="pill" data-a="ok">Speichern</button></div>`, a => {
    if (a !== 'ok') return;
    const n = $('plName').value.trim();
    if (!n) return $('plName').focus();
    closeSheet(); cb(n);
  });
  const i = $('plName');
  i.onkeydown = e => { if (e.key === 'Enter') { e.preventDefault(); $('sheetBody').querySelector('[data-a=ok]').click(); } };
  setTimeout(() => { i.focus(); i.select(); }, 80);
}
function pickListSheet(ids) {
  openSheet(`<div class="sh"><h3>Zur Playlist hinzufügen${ids.length > 1 ? ` <small>· ${ids.length} Titel</small>` : ''}</h3></div>
    ${opt('new', 'i-plus', 'Neue Playlist')}${lists.map((l, i) => opt('l' + i, 'i-list', `${esc(l.name)}<small class="cnt">${plTracks(l).length}</small>`)).join('')}`, a => {
    if (a === 'new') return nameSheet('Neue Playlist', '', n => { addToList(newList(n), ids); render(); });
    addToList(lists[+a.slice(1)], ids); closeSheet(); render();
  });
}
function pickTracksSheet(l) {
  const sel = new Set();
  let q = '';
  const avail = () => tracks.filter(t => !l.ids.includes(t.id) && (!q || `${t.title} ${t.artist} ${t.album}`.toLowerCase().includes(q)));
  const rows = () => { const a = avail(); return a.length ? a.map(t => `<button class="pick ${sel.has(t.id) ? 'on' : ''}" data-a="t:${esc(t.id)}"><img loading="lazy" src="${img(t)}" alt=""><span><b>${esc(t.title)}</b><small>${esc(t.artist)}</small></span><i><svg><use href="#i-check"/></svg></i></button>`).join('') : `<p class="note">${q ? 'Nichts gefunden.' : 'Alle Titel sind schon in der Playlist.'}</p>`; };
  const bar = () => { const b = $('pickGo'); b.disabled = !sel.size; b.textContent = sel.size ? `${sel.size} Titel hinzufügen` : 'Titel auswählen'; };
  openSheet(`<div class="sh"><h3>Titel hinzufügen <small>· ${esc(l.name)}</small></h3></div>
    <div class="pickq"><input id="pickQ" type="search" placeholder="Suchen" autocomplete="off"></div>
    <div id="pickList">${rows()}</div>
    <div class="pickbar"><button class="pill" id="pickGo" data-a="go" disabled>Titel auswählen</button></div>`, (a, b) => {
    if (a === 'go') { const ids = tracks.filter(t => sel.has(t.id)).map(t => t.id); if (!ids.length) return; addToList(l, ids); closeSheet(); render(); return; }
    const id = a.slice(2);
    sel.has(id) ? sel.delete(id) : sel.add(id);
    b.classList.toggle('on', sel.has(id)); bar();
  });
  $('pickQ').oninput = e => { q = e.target.value.trim().toLowerCase(); $('pickList').innerHTML = rows(); };
}
function subSheet() {
  if (sub?.type === 'pl') {
    const l = plById(sub.key); if (!l) return;
    let conf = false;
    openSheet(`<div class="sh"><h3>${esc(l.name)}<br><small>Playlist · ${plTracks(l).length} Titel</small></h3></div>
      ${opt('add', 'i-plus', 'Titel hinzufügen')}${opt('ren', 'i-edit', 'Umbenennen')}${opt('del', 'i-x', 'Playlist löschen', 'danger')}
      <p class="note">Beim Löschen der Playlist bleiben die Titel in der App.</p>`, (a, b) => {
      if (a === 'add') return pickTracksSheet(l);
      if (a === 'ren') return nameSheet('Playlist umbenennen', l.name, n => { l.name = n; lists.sort((x, y) => coll.compare(x.name, y.name)); saveLists(); render(); });
      if (a === 'del') {
        if (!conf) { conf = true; b.lastChild.textContent = 'Wirklich löschen? Nochmal tippen'; return; }
        lists = lists.filter(x => x !== l); saveLists(); sub = null; render(); toast('Playlist gelöscht');
      }
      closeSheet();
    });
  } else if (sub) {
    openSheet(`<div class="sh"><h3>${esc(sub.key)}<br><small>${shown.length} Titel</small></h3></div>${opt('pl', 'i-list', 'Alle zur Playlist hinzufügen')}${opt('queue', 'i-queue', 'Alle zur Warteschlange hinzufügen')}`, a => {
      if (a === 'pl') return pickListSheet(shown.slice());
      if (!cur()) { playList(shown, 0); closeSheet(); return; }
      st.queue.push(...shown); st.orig.push(...shown); save(true); updNow(); toast(`${shown.length} Titel zur Warteschlange hinzugefügt`); closeSheet();
    });
  }
}

/* Sortieren per Ziehen (Griff rechts in der Zeile) */
function startDrag(e, handle) {
  const l = sub?.type === 'pl' && plById(sub.key);
  if (!l || (e.pointerType === 'mouse' && e.button !== 0)) return;
  e.preventDefault();
  const row = handle.closest('.row'), rows = [...$('list').querySelectorAll('.row[data-i]')];
  const from = rows.indexOf(row), h = row.getBoundingClientRect().height, y0 = e.clientY, s0 = scrollY;
  let to = from, lastY = e.clientY, raf = 0;
  try { handle.setPointerCapture(e.pointerId); } catch (x) {}
  $('list').classList.add('sorting'); row.classList.add('dragging');
  navigator.vibrate?.(15);
  const upd = () => {
    const dy = lastY - y0 + (scrollY - s0);
    row.style.transform = `translateY(${dy}px)`;
    to = Math.max(0, Math.min(rows.length - 1, from + Math.round(dy / h)));
    rows.forEach((r, i) => { if (r === row) return; const sh = from < to && i > from && i <= to ? -h : from > to && i < from && i >= to ? h : 0; r.style.transform = sh ? `translateY(${sh}px)` : ''; });
  };
  const rand = () => {   // am Rand automatisch scrollen
    const oben = 130, unten = innerHeight - 170;
    const v = lastY < oben ? -(oben - lastY) / 5 : lastY > unten ? (lastY - unten) / 5 : 0;
    if (v) { scrollBy(0, Math.max(-24, Math.min(24, v))); upd(); }
    raf = requestAnimationFrame(rand);
  };
  raf = requestAnimationFrame(rand);
  const move = ev => { lastY = ev.clientY; upd(); };
  const end = () => {
    cancelAnimationFrame(raf);
    handle.removeEventListener('pointermove', move); handle.removeEventListener('pointerup', end); handle.removeEventListener('pointercancel', end);
    rows.forEach(r => { r.style.transform = ''; });
    $('list').classList.remove('sorting'); row.classList.remove('dragging');
    if (to !== from) { const ids = shown.slice(); ids.splice(to, 0, ids.splice(from, 1)[0]); l.ids = ids; saveLists(); }
    render();
  };
  handle.addEventListener('pointermove', move); handle.addEventListener('pointerup', end); handle.addEventListener('pointercancel', end);
}

async function libSheet() {
  let est = '';
  try { const e = await navigator.storage.estimate(); est = `${(e.usage / 1048576).toFixed(0)} MB belegt von ca. ${(e.quota / 1073741824).toFixed(0)} GB verfügbar`; } catch (e) {}
  let confirmAll = false;
  openSheet(`<div class="sh"><h3>Bibliothek <small>· ${tracks.length} Titel</small></h3></div>
    ${opt('add', 'i-plus', 'Musik hinzufügen')}${opt('timer', 'i-timer', 'Sleep-Timer')}
    ${tracks.length ? opt('clear', 'i-x', 'Alle Titel aus der App entfernen', 'danger') : ''}
    ${est ? `<p class="note">${est}<br>Die Musik wird in der App gespeichert. Die Originaldateien auf dem Handy bleiben unverändert.</p>` : ''}`, async (a, b) => {
    if (a === 'add') { closeSheet(); return $('file').click(); }
    if (a === 'timer') return timerSheet();
    if (a === 'clear') {
      if (!confirmAll) { confirmAll = true; b.lastChild.textContent = 'Wirklich alle entfernen? Nochmal tippen'; return; }
      A.pause(); A.removeAttribute('src');
      try { await tx('readwrite', s => s.clear()); } catch (e) {}
      for (const u of urls.values()) URL.revokeObjectURL(u);
      urls.clear(); tracks = []; byId.clear(); st = { queue: [], orig: [], idx: -1, mode: st.mode }; sub = null;
      lists.forEach(l => { l.ids = []; }); saveLists();   // Playlists bleiben als leere Listen erhalten
      save(true); updNow(); render(); toast('Bibliothek geleert');
    }
    closeSheet();
  });
}

/* ---------- Player öffnen/schließen (Zurück-Taste schließt) ---------- */
let pushed = false;
function openPlayer() { if (!cur()) return; $('player').hidden = false; try { if (location.hash !== '#player') { location.hash = 'player'; pushed = true; } } catch (e) {} }
function closePlayer() { $('player').hidden = true; if (pushed && location.hash === '#player') { pushed = false; history.back(); } }
addEventListener('hashchange', () => { if (location.hash !== '#player') { pushed = false; $('player').hidden = true; } else if (cur()) $('player').hidden = false; });

let toastT;
function toast(m) { const t = $('toast'); t.textContent = m; t.hidden = false; clearTimeout(toastT); toastT = setTimeout(() => t.hidden = true, 2200); }

/* ---------- Events ---------- */
$('bAdd').onclick = $('bAdd2').onclick = () => $('file').click();
$('file').onchange = e => { const f = e.target.files; if (f?.length) importFiles(f); e.target.value = ''; };
$('bSearch').onclick = () => { const s = $('searchBar'); s.hidden = !s.hidden; if (!s.hidden) $('q').focus(); else { $('q').value = ''; render(); } };
$('q').oninput = render;
$('bLibMore').onclick = libSheet;
$('tabs').onclick = e => { const b = e.target.closest('[data-tab]'); if (!b) return; tab = b.dataset.tab; document.querySelectorAll('#tabs button').forEach(x => x.classList.toggle('on', x === b)); render(); };
$('bSubBack').onclick = () => { sub = null; render(); };
$('bSubMore').onclick = subSheet;
$('list').onpointerdown = e => { const d = e.target.closest('.drag'); if (d) startDrag(e, d); };
$('list').onclick = e => {
  if (e.target.closest('.drag')) return;
  if (e.target.closest('[data-newpl]')) return nameSheet('Neue Playlist', '', n => { const l = newList(n); render(); openGroup('pl', l.id); pickTracksSheet(l); });
  const pl = e.target.closest('[data-pl]'); if (pl) return openGroup('pl', pl.dataset.pl);
  if (e.target.closest('[data-pladd]')) { const l = plById(sub?.key); return l && pickTracksSheet(l); }
  const m = e.target.closest('[data-more]'); if (m) return trackSheet(byId.get(shown[m.dataset.more]));
  const pa = e.target.closest('[data-pa]'); if (pa) return playList(shown, 0, pa.dataset.pa === 'shuffle');
  const g = e.target.closest('[data-g]'); if (g) return openGroup(tab === 'artists' ? 'artist' : 'album', groups[g.dataset.g].name);
  const r = e.target.closest('.row[data-i]'); if (r) { const id = shown[r.dataset.i]; if (id === st.queue[st.idx]) return openPlayer(); playList(shown, +r.dataset.i); }
};
$('list').onkeydown = e => { if (e.key === 'Enter' && e.target.matches('.row')) e.target.click(); };
$('mini').onclick = e => { if (!e.target.closest('button')) openPlayer(); };
$('mPlay').onclick = toggle;
$('mQueue').onclick = $('bQueue').onclick = queueSheet;
$('pClose').onclick = closePlayer;
$('pMore').onclick = () => cur() && trackSheet(cur(), true);
$('pFav').onclick = () => toggleFav(cur());
$('pTimer').onclick = timerSheet;
$('bPlay').onclick = toggle;
$('bNext').onclick = () => next(false);
$('bPrev').onclick = prev;
$('bMode').onclick = cycleMode;
$('seek').oninput = () => { dragging = true; const d = A.duration || 0, p = $('seek').value / 1000; $('seek').style.setProperty('--p', p * 100 + '%'); $('tCur').textContent = fmt2(p * d); };
$('seek').onchange = () => { const d = A.duration || 0; if (d) A.currentTime = $('seek').value / 1000 * d; dragging = false; posState(); };

// Wischen nach unten schließt den Player
let y0 = null;
$('player').addEventListener('touchstart', e => { y0 = e.target.closest('#seek') ? null : e.touches[0].clientY; }, { passive: true });
$('player').addEventListener('touchend', e => { if (y0 != null && e.changedTouches[0].clientY - y0 > 110) closePlayer(); y0 = null; });

A.addEventListener('play', updPlay);
A.addEventListener('pause', () => { updPlay(); save(true); });
A.addEventListener('timeupdate', () => { updTime(); tick(); save(); });
A.addEventListener('loadedmetadata', () => {
  updTime(); posState();
  const t = cur();
  if (t && !t.duration && isFinite(A.duration)) { t.duration = A.duration; dbPut(t).catch(() => {}); }
});
A.addEventListener('ended', () => {
  if (timer.eot) { timer.eot = false; tick(); A.currentTime = 0; toast('Sleep-Timer: Wiedergabe gestoppt'); return; }
  next(true);
});
A.addEventListener('playing', () => { fehlerFolge = 0; });
A.addEventListener('error', () => {
  if (!A.getAttribute('src')) return;
  const t = cur(), name = t ? `„${t.title}“` : 'Dieser Titel';
  if (!wantPlay || st.queue.length < 2) { wantPlay = false; return toast(`${name} kann nicht abgespielt werden`); }
  if (timer.eot) { timer.eot = false; tick(); wantPlay = false; return toast(`${name} kann nicht abgespielt werden. Sleep-Timer: Wiedergabe gestoppt`); }
  if (++fehlerFolge >= st.queue.length) { wantPlay = false; fehlerFolge = 0; return toast('Kein Titel in der Warteschlange lässt sich abspielen'); }
  toast(`${name} kann nicht abgespielt werden, weiter mit dem nächsten`);
  setTimeout(() => { if (!wantPlay) return; st.idx = (st.idx + 1) % st.queue.length; load(true); }, 900);
});
addEventListener('pagehide', () => save(true));
document.addEventListener('visibilitychange', () => { if (document.hidden) save(true); });

if ('mediaSession' in navigator) {
  const ms = navigator.mediaSession, set = (a, f) => { try { ms.setActionHandler(a, f); } catch (e) {} };
  set('play', play);
  set('pause', pause);
  set('previoustrack', prev);
  set('nexttrack', () => next(false));
  set('seekto', d => { A.currentTime = d.seekTime; posState(); });
  set('seekbackward', d => { A.currentTime = Math.max(0, A.currentTime - (d.seekOffset || 10)); posState(); });
  set('seekforward', d => { A.currentTime = Math.min(A.duration || 0, A.currentTime + (d.seekOffset || 10)); posState(); });
  set('stop', pause);
}

/* ---------- Start ---------- */
(async () => {
  try {
    db = await openDB();
    tracks = (await tx('readonly', s => s.getAll())) || [];
  } catch (e) {
    db = null;
    toast('Speichern nicht möglich: Titel bleiben nur bis zum Schließen');
  }
  for (const t of tracks) byId.set(t.id, t);
  loadLists(); sortTracks(); updMode(); render(); restore(); updPlay(); updTime();
  if (location.hash === '#player' && !cur()) $('player').hidden = true;
  try { if ('serviceWorker' in navigator && location.protocol === 'https:') navigator.serviceWorker.register('sw.js').catch(() => {}); } catch (e) {}
})();
}
