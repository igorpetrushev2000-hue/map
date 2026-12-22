'use strict';
/* Кентрон 3D: офлайн-карта центра Еревана на данных OpenStreetMap.
   Разделы: 1 настройки · 2 геометрия · 3 разбор OSM · 4 загрузка · 5 база на телефоне
            6 WebGL · 7 камера и жесты · 8 подписи и метки · 9 объекты · 10 интерфейс · 11 запуск */

/* ───────── 1. Настройки ───────── */
const BOX = [40.157, 44.480, 40.205, 44.541];            // юг, запад, север, восток
const LAT0 = 40.181, LON0 = 44.5125;
const KY = 111035, KX = 111413 * Math.cos(LAT0 * Math.PI / 180) - 93;
const toXY = (lat, lon) => [(lon - LON0) * KX, (lat - LAT0) * KY];
const toLL = (x, y) => [+(LAT0 + y / KY).toFixed(7), +(LON0 + x / KX).toFixed(7)];
const [X0, Y0] = toXY(BOX[0], BOX[1]), [X1, Y1] = toXY(BOX[2], BOX[3]);
const FLOOR = 3.2;
const clamp = (v, a, b) => v < a ? a : v > b ? b : v;
const tick = () => new Promise(r => setTimeout(r));

/* ───────── 2. Геометрия. Кольцо = плоский массив [x,y,x,y…] без повтора первой точки ───────── */
function area(r) { let s = 0; for (let i = 0, n = r.length, j = n - 2; i < n; j = i, i += 2) s += r[j] * r[i + 1] - r[i] * r[j + 1]; return s / 2; }
function inRing(r, x, y) {
  let c = false;
  for (let i = 0, n = r.length, j = n - 2; i < n; j = i, i += 2)
    if ((r[i + 1] > y) !== (r[j + 1] > y) && x < (r[j] - r[i]) * (y - r[i + 1]) / (r[j + 1] - r[i + 1]) + r[i]) c = !c;
  return c;
}
const inPoly = (rs, x, y) => inRing(rs[0], x, y) && !rs.slice(1).some(h => inRing(h, x, y));
function center(r) {
  let x = 0, y = 0, a = 0;
  for (let i = 0, n = r.length, j = n - 2; i < n; j = i, i += 2) { const k = r[j] * r[i + 1] - r[i] * r[j + 1]; a += k; x += (r[j] + r[i]) * k; y += (r[j + 1] + r[i + 1]) * k; }
  if (Math.abs(a) < 1e-6) return [r[0], r[1]];
  return [x / (3 * a), y / (3 * a)];
}
function rev(r) { const o = []; for (let i = r.length - 2; i >= 0; i -= 2) o.push(r[i], r[i + 1]); return o; }
const orient = rs => rs.map((r, i) => (area(r) > 0) === (i === 0) ? r : rev(r));   // контур против часовой, дыры по часовой
function segDist(px, py, ax, ay, bx, by) {
  const dx = bx - ax, dy = by - ay, t = clamp(((px - ax) * dx + (py - ay) * dy) / (dx * dx + dy * dy || 1), 0, 1);
  return Math.hypot(px - ax - t * dx, py - ay - t * dy);
}

/* Триангуляция многоугольника с дырами методом отсечения ушей. Возвращает {v, t}. */
function triangulate(rs) {
  const v = [].concat(...rs), t = [];
  const N = i => ({ i, x: v[2 * i], y: v[2 * i + 1], p: null, n: null });
  const list = (s, e) => { let f = null, l = null; for (let i = s; i < e; i++) { const a = N(i); if (l) { l.n = a; a.p = l; } else f = a; l = a; } l.n = f; f.p = l; return f; };
  const A = (a, b, c) => (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x);   // >0 — левый поворот
  const eq = (a, b) => a.x === b.x && a.y === b.y;
  const del = a => { a.p.n = a.n; a.n.p = a.p; };
  const clean = s => { let a = s, again; do { again = false; if (a !== a.n && a.n !== a.p && (eq(a, a.n) || A(a.p, a, a.n) === 0)) { del(a); a = s = a.p; again = true; } else a = a.n; } while (again || a !== s); return s; };
  const inT = (a, b, c, p) => A(a, b, p) >= 0 && A(b, c, p) >= 0 && A(c, a, p) >= 0;
  let o = 0, k = 0, outer; const holes = [];
  for (const r of rs) { const n = r.length / 2, l = list(o, o + n); o += n; if (k++) { let m = l, q = l; do { if (q.x < m.x) m = q; q = q.n; } while (q !== l); holes.push(m); } else outer = l; }
  holes.sort((a, b) => a.x - b.x);
  for (const h of holes) {
    let p = outer, qx = -Infinity, m = null;                      // мост от дыры к контуру
    do { if (h.y <= p.y !== h.y < p.n.y || (h.y >= Math.min(p.y, p.n.y) && h.y <= Math.max(p.y, p.n.y) && p.y !== p.n.y)) {
      const x = p.x + (h.y - p.y) * (p.n.x - p.x) / (p.n.y - p.y); if (x <= h.x && x > qx) { qx = x; m = p.x < p.n.x ? p : p.n; } } p = p.n; } while (p !== outer);
    if (!m) continue;
    const stop = m, mx = m.x, my = m.y; let best = Infinity; p = m;
    const T0 = h.y < my ? h : { x: qx, y: h.y }, T1 = { x: mx, y: my }, T2 = h.y < my ? { x: qx, y: h.y } : h;
    do { if (h.x >= p.x && p.x >= mx && h.x !== p.x && (inT(T0, T1, T2, p) || inT(T2, T1, T0, p))) {
      const tan = Math.abs(h.y - p.y) / (h.x - p.x);
      const local = A(p.p, p, p.n) >= 0 ? A(p, h, p.n) <= 0 && A(p, p.p, h) <= 0 : A(p, h, p.p) > 0 || A(p, p.n, h) > 0;
      if (local && (tan < best || (tan === best && p.x > m.x))) { m = p; best = tan; } } p = p.n; } while (p !== stop);
    const a2 = N(m.i), b2 = N(h.i), an = m.n, bp = h.p;
    m.n = h; h.p = m; a2.n = an; an.p = a2; b2.n = a2; a2.p = b2; bp.n = b2; b2.p = bp;
  }
  let e = clean(outer), stop = e, pass = 0, guard = 0;
  const ear = b => { const a = b.p, c = b.n; if (A(a, b, c) <= 0) return false; let p = c.n; while (p !== a) { if (!eq(p, a) && !eq(p, b) && !eq(p, c) && inT(a, b, c, p) && A(p.p, p, p.n) <= 0) return false; p = p.n; } return true; };
  while (e.p !== e.n && guard++ < 200000) {
    const pr = e.p, nx = e.n;
    if (ear(e)) { t.push(pr.i, e.i, nx.i); del(e); e = nx.n; stop = nx.n; pass = 0; continue; }
    e = nx;
    if (e === stop) {
      if (pass === 0) { e = stop = clean(e); pass = 1; }
      else { let q = e, done = false; do { if (A(q.p, q, q.n) > 0) { t.push(q.p.i, q.i, q.n.i); const z = q.n; del(q); e = stop = z; done = true; break; } q = q.n; } while (q !== e); pass = 0; if (!done) break; }
    }
  }
  return { v, t };
}

/* ───────── 3. Разбор данных OpenStreetMap ───────── */
const ROAD = { motorway: [15, 0], trunk: [15, 0], primary: [14, 0], secondary: [12, 0], tertiary: [10, 1], unclassified: [7, 2], residential: [7, 2], living_street: [6, 2], pedestrian: [7, 3], service: [4, 4], motorway_link: [7, 1], trunk_link: [7, 1], primary_link: [7, 1], secondary_link: [7, 1], tertiary_link: [6, 2], track: [3, 5], footway: [2, 5], path: [1.6, 5], steps: [2.4, 5], cycleway: [2, 5] };
const nm = t => t['name:ru'] || t['name:en'] || t.name || t['name:hy'] || '';
const allNames = t => [...new Set([t['name:ru'], t.name, t['name:en'], t['name:hy'], t.old_name, t.alt_name].filter(Boolean))].join(' ').toLowerCase();
const num = s => { const v = parseFloat(String(s ?? '').replace(',', '.')); return isFinite(v) ? v : null; };
function guessHeight(kind, a) {
  if (/^(garage|garages|shed|kiosk|hut|roof|carport|service|toilets)$/.test(kind)) return 3.2;
  if (/^(house|detached|bungalow)$/.test(kind)) return 6;
  if (/^(church|cathedral|chapel|mosque)$/.test(kind)) return 14;
  if (/^(apartments|residential|hotel|office)$/.test(kind)) return a < 180 ? 7 : 16;
  return a < 70 ? 3.5 : a < 160 ? 5.5 : a < 350 ? 9 : 13;
}
// Вид организации по-русски
const KIND = { bank: 'Банк', atm: 'Банкомат', cafe: 'Кафе', restaurant: 'Ресторан', fast_food: 'Быстрое питание', bar: 'Бар', pub: 'Паб', nightclub: 'Ночной клуб', pharmacy: 'Аптека', clinic: 'Клиника', hospital: 'Больница', dentist: 'Стоматология', doctors: 'Врачи', school: 'Школа', kindergarten: 'Детский сад', university: 'Университет', college: 'Колледж', library: 'Библиотека', theatre: 'Театр', cinema: 'Кинотеатр', post_office: 'Почта', police: 'Полиция', embassy: 'Посольство', diplomatic: 'Дипломатическое представительство', courthouse: 'Суд', townhall: 'Администрация', place_of_worship: 'Храм', fuel: 'Заправка', parking: 'Парковка', bureau_de_change: 'Обмен валюты', car_rental: 'Прокат автомобилей', car_wash: 'Автомойка', marketplace: 'Рынок', arts_centre: 'Центр искусств', community_centre: 'Общественный центр', payment_terminal: 'Платёжный терминал', language_school: 'Языковая школа', music_school: 'Музыкальная школа', driving_school: 'Автошкола', casino: 'Казино', fountain: 'Фонтан', toilets: 'Туалет', veterinary: 'Ветеринар',
  supermarket: 'Супермаркет', convenience: 'Продукты', clothes: 'Одежда', shoes: 'Обувь', jewelry: 'Ювелирный магазин', hairdresser: 'Парикмахерская', beauty: 'Салон красоты', electronics: 'Электроника', computer: 'Компьютеры', mobile_phone: 'Мобильная связь', bakery: 'Пекарня', confectionery: 'Кондитерская', pastry: 'Кондитерская', florist: 'Цветы', books: 'Книги', gift: 'Подарки', optician: 'Оптика', cosmetics: 'Косметика', perfumery: 'Парфюмерия', furniture: 'Мебель', sports: 'Спорттовары', toys: 'Игрушки', travel_agency: 'Турагентство', wine: 'Вино', alcohol: 'Алкоголь', tobacco: 'Табак', car_repair: 'Автосервис', mall: 'Торговый центр', department_store: 'Универмаг', stationery: 'Канцтовары', photo: 'Фотоуслуги', copyshop: 'Копицентр', laundry: 'Прачечная', dry_cleaning: 'Химчистка', tailor: 'Ателье', bag: 'Сумки', carpet: 'Ковры', art: 'Искусство', antiques: 'Антиквариат', hardware: 'Хозтовары', watches: 'Часы', bookmaker: 'Букмекер', lottery: 'Лотерея', pawnbroker: 'Ломбард', massage: 'Массаж', tattoo: 'Тату-салон',
  company: 'Компания', insurance: 'Страхование', lawyer: 'Юристы', notary: 'Нотариус', estate_agent: 'Недвижимость', government: 'Государственное учреждение', it: 'IT-компания', telecommunication: 'Связь', ngo: 'Общественная организация', association: 'Ассоциация', financial: 'Финансы', accountant: 'Бухгалтерия', architect: 'Архитекторы', newspaper: 'Редакция', political_party: 'Политическая партия', educational_institution: 'Учебное заведение', coworking: 'Коворкинг', logistics: 'Логистика', tax_advisor: 'Налоговый консультант',
  hotel: 'Гостиница', hostel: 'Хостел', guest_house: 'Гостевой дом', apartment: 'Апартаменты', museum: 'Музей', gallery: 'Галерея', attraction: 'Достопримечательность', artwork: 'Памятник искусства', information: 'Информация', viewpoint: 'Смотровая площадка', monument: 'Памятник', memorial: 'Мемориал', fitness_centre: 'Фитнес', sports_centre: 'Спортцентр', stadium: 'Стадион', park: 'Парк', garden: 'Сад', playground: 'Детская площадка', laboratory: 'Лаборатория', psychotherapist: 'Психотерапевт', physiotherapist: 'Физиотерапевт' };
const isOrg = t => !!(t.amenity || t.shop || t.office || t.tourism || t.healthcare || t.craft || t.historic || (t.leisure && !/^(park|garden|pitch|playground|track|swimming_pool)$/.test(t.leisure)) || t.railway === 'station' || t.station);
const clsOf = t => t.railway === 'station' || t.station ? 'm' : t.shop ? 's' : t.office || t.craft || t.healthcare ? 'o' : t.amenity ? 'a' : t.tourism || t.historic ? 't' : t.leisure ? 'g' : '';
const kindOf = t => { for (const k of ['amenity', 'shop', 'office', 'healthcare', 'tourism', 'leisure', 'historic', 'craft']) if (KIND[t[k]]) return KIND[t[k]]; return t.place === 'square' ? 'Площадь' : ''; };
const splitTel = v => [...new Set(String(v || '').split(/[;,\n]|\s\/\s/).map(x => x.trim()).filter(x => x.replace(/\D/g, '').length >= 5))];
function joinRings(parts) {                                        // сборка колец из кусков отношения
  const out = [], pool = parts.map(p => p.slice()); let bad = false;
  while (pool.length) {
    let r = pool.pop();
    for (;;) {
      const n = r.length; if (n >= 8 && r[0] === r[n - 2] && r[1] === r[n - 1]) { out.push(r.slice(0, -2)); break; }
      const i = pool.findIndex(q => (q[0] === r[n - 2] && q[1] === r[n - 1]) || (q[q.length - 2] === r[n - 2] && q[q.length - 1] === r[n - 1]));
      if (i < 0) { bad = true; break; }
      let q = pool.splice(i, 1)[0]; if (!(q[0] === r[n - 2] && q[1] === r[n - 1])) q = rev(q);
      r = r.concat(q.slice(2));
    }
  }
  return { rings: out, bad };
}
function compileOSM(elements) {
  const nodes = new Map(), ways = new Map(), rels = new Map();
  for (const e of elements) {
    if (e.type === 'node') { const o = nodes.get(e.id); if (o) { if (e.tags && !o.t) o.t = e.tags; } else { const [x, y] = toXY(e.lat, e.lon); nodes.set(e.id, { x: Math.round(x * 10) / 10, y: Math.round(y * 10) / 10, t: e.tags }); } }
    else if (e.type === 'way') { const o = ways.get(e.id); if (!o || (e.tags && !o.tags)) ways.set(e.id, e); }
    else if (e.type === 'relation') rels.set(e.id, e);
  }
  const line = w => { const o = []; for (const id of w.nodes || []) { const n = nodes.get(id); if (!n) continue; const l = o.length; if (l && o[l - 2] === n.x && o[l - 1] === n.y) continue; o.push(n.x, n.y); } return o; };
  const near = r => { for (let i = 0; i < r.length; i += 2) if (r[i] > X0 - 150 && r[i] < X1 + 150 && r[i + 1] > Y0 - 150 && r[i + 1] < Y1 + 150) return true; return false; };
  const M = { b: [], g: [], r: [], p: [], streets: [], date: Date.now(), v: 2 }, ruStreet = new Map();
  for (const w of ways.values()) { const t = w.tags; if (t && t.highway && t.name) for (const k of ['name', 'name:en', 'name:hy', 'name:ru']) if (t[k]) ruStreet.set(t[k], nm(t)); }
  const addr = t => { const s = t['addr:street:ru'] || ruStreet.get(t['addr:street']) || t['addr:street'] || t['addr:place'] || '', n = t['addr:housenumber'] || ''; return s && n ? s + ', ' + n : s || n; };
  const parts = [];
  const orgs = new Set(), org = (id, t, x, y, bid) => {
    const n = nm(t); if (!n || orgs.has(id) || x < X0 || x > X1 || y < Y0 || y > Y1) return; orgs.add(id); const k = kindOf(t), o = { id, x, y, n, q: allNames(t) + ' ' + k.toLowerCase(), c: clsOf(t), k, a: addr(t), s: 0 };
    const ph = [t.phone, t['contact:phone'], t['contact:mobile'], t.mobile].flatMap(splitTel); if (ph.length) o.ph = [...new Set(ph)].join('; ');
    const put = (f, v) => { if (v) o[f] = String(v).slice(0, 300); }; put('hr', t.opening_hours); put('w', t.website || t['contact:website'] || t.url); put('em', t.email || t['contact:email']); put('lv', t['addr:floor'] || String(t.level ?? '').split(';').map(v => v.trim()).filter(v => /^-?\d+$/.test(v)).map(v => +v < 0 ? v : +v + 1).join(', ')); put('cd', t['check_date:opening_hours'] || t.check_date); put('br', t['brand:wikidata']); put('bn', nm({ name: t['branch:ru'] || t['branch:en'] || t.branch })); if (bid) o.bid = bid; M.p.push(o);
  };
  const poly = (id, t, rs) => {
    rs = rs.filter(r => r.length >= 6 && Math.abs(area(r)) > 1); if (!rs.length || !near(rs[0])) return;
    rs = orient(rs);
    const isPart = t['building:part'] && t['building:part'] !== 'no', isB = t.building && t.building !== 'no';
    if (isB || isPart) {
      if (t.location === 'underground' || num(t.layer) < 0) return;
      const a = Math.abs(area(rs[0])), lv = num(t['building:levels']), rh = num(t['roof:height']) || 0, kind = t.building || t['building:part'];
      let h = num(t.height), est = false;
      if (!h) if (lv) h = lv * FLOOR + 1 + rh; else { h = guessHeight(kind, a); est = true; }
      let m = num(t.min_height); if (m == null) m = num(t['building:min_level']) ? num(t['building:min_level']) * FLOOR : 0;
      const sp = /church|cathedral|chapel|mosque/.test(kind) || t.amenity === 'place_of_worship' ? 2 : /theatre|museum|government|public|civic|university|train_station|stadium/.test(kind + ' ' + (t.amenity || '') + ' ' + (t.tourism || '')) ? 1 : 0;
      const o = { id, r: rs, h: clamp(h, 2, 200), m: clamp(m, 0, h - .5), l: lv || 0, e: est, n: nm(t), a: addr(t), u: t['addr:housenumber'] || '', q: allNames(t), sp, c: center(rs[0]), ar: a };
      const rf = t['roof:shape']; if (/^(pyramidal|cone|conical|dome|onion)$/.test(rf || '') && rs.length === 1) { o.rf = /dome|onion/.test(rf) ? 'd' : 'p'; o.rh = rh || Math.min(Math.sqrt(a) * .5, h * .5); }
      (isPart && !isB ? parts : M.b).push(o); if (isB && isOrg(t)) org(id, t, o.c[0], o.c[1], id); return;
    }
    const L = t.landuse, S = t.leisure, U = t.natural; let k = -1;
    if (U === 'water' || t.waterway === 'riverbank' || L === 'reservoir' || S === 'swimming_pool' || t.amenity === 'fountain') k = 3;
    else if (U === 'wood' || L === 'forest' || U === 'scrub') k = 1;
    else if (S === 'pitch' || S === 'track' || S === 'playground') k = 2;
    else if (S === 'park' || S === 'garden' || L === 'grass' || L === 'recreation_ground' || L === 'cemetery' || L === 'village_green' || L === 'orchard' || U === 'grassland' || U === 'heath' || L === 'meadow') k = 0;
    else if (t.highway || t.place === 'square' || t.amenity === 'parking') k = 4;
    if (k >= 0) { M.g.push({ k, r: rs }); const n = nm(t); if (n) { const [x, y] = center(rs[0]); M.p.push({ id, x, y, n, q: allNames(t), c: k === 3 ? 'w' : 'g', k: kindOf(t), s: Math.abs(area(rs[0])) }); } }
    else if (isOrg(t)) org(id, t, ...center(rs[0]));
  };
  const used = new Set();
  for (const r of rels.values()) {
    const t = r.tags || {}; if (t.type !== 'multipolygon') continue;
    const o = [], i = [];
    for (const m of r.members || []) { if (m.type !== 'way') continue; const w = ways.get(m.ref); if (!w) continue; const l = line(w); if (l.length >= 4) (m.role === 'inner' ? i : o).push(l); if ((t.building || t['building:part']) && w.tags && w.tags.building) used.add(w.id); }
    const O = joinRings(o).rings, I = joinRings(i).rings;
    O.forEach((ring, k) => poly('r' + r.id + (k ? '.' + k : ''), t, [ring, ...I.filter(h => inRing(ring, h[0], h[1]) || inRing(ring, (h[0] + h[2]) / 2, (h[1] + h[3]) / 2))]));
  }
  for (const w of ways.values()) {
    const t = w.tags; if (!t || used.has(w.id)) continue;
    const l = line(w); if (l.length < 4) continue;
    const closed = w.nodes[0] === w.nodes[w.nodes.length - 1] && l.length >= 8;
    if (t.highway && !(closed && t.area === 'yes')) {
      const c = ROAD[t.highway]; if (!c || !near(l)) continue;
      const under = t.tunnel && t.tunnel !== 'no'; if (under && c[1] > 3) continue;
      const lanes = num(t.lanes);
      M.r.push({ p: l, w: num(t.width) && num(t.width) < 40 ? num(t.width) : lanes && c[1] < 3 ? Math.max(c[0] * .6, lanes * 3.2) : c[0], c: c[1], n: c[1] < 5 ? nm(t) : '', q: allNames(t) });
    } else if (t.railway === 'rail' && !(t.tunnel && t.tunnel !== 'no')) { if (near(l)) M.r.push({ p: l, w: 2, c: 6, n: '' }); }
    else if (/^(river|canal|stream)$/.test(t.waterway || '') && !(t.tunnel && t.tunnel !== 'no')) { if (near(l)) M.r.push({ p: l, w: t.waterway === 'river' ? 9 : 2.5, c: 7, n: '' }); }
    else if (closed) poly('w' + w.id, t, [l.slice(0, 2).every((v, i) => v === l[l.length - 2 + i]) ? l.slice(0, -2) : l]);
  }
  // Здание, подробно описанное частями, рисуем частями, а сам контур оставляем только для поиска и нажатий
  const grid = buildGrid(M.b), cover = new Map();
  for (const p of parts) { const b = findAt(M.b, grid, p.c[0], p.c[1]); if (b) { cover.set(b, (cover.get(b) || 0) + p.ar); p.of = b.id; p.n = b.n; p.a = b.a; p.u = ''; p.q = ''; p.sp = b.sp; } }
  for (const [b, s] of cover) if (s >= b.ar * .5) { b.hid = 1; }
  for (const p of parts) if (!p.of || M.b.some(b => b.id === p.of && b.hid) || p.m > 0) M.b.push(p);
  for (const [id, n] of nodes) if (n.t && isOrg(n.t)) org('n' + id, n.t, n.x, n.y);
  // Филиалам без телефона подходит общий номер сети, если он повторяется у нескольких филиалов
  const nets = new Map(); for (const p of M.p) if (p.br) { let g = nets.get(p.br); if (!g) nets.set(p.br, g = { t: new Map(), w: '' }); for (const x of splitTel(p.ph)) { const k = x.replace(/\D/g, ''); const e = g.t.get(k) || [x, 0]; e[1]++; g.t.set(k, e); } if (p.w && !g.w) g.w = p.w; }
  for (const p of M.p) if (p.br) { const g = nets.get(p.br); if (!p.ph) { const e = [...g.t.values()].sort((a, b) => b[1] - a[1])[0]; if (e && e[1] > 1) { p.ph = e[0]; p.net = 1; } } if (!p.w && g.w) p.w = g.w; }
  // Подписи улиц: точки вдоль линий не чаще чем через 200 м
  const by = new Map();
  for (const r of M.r) if (r.n && r.c < 5) { let g = by.get(r.n); if (!g) by.set(r.n, g = { n: r.n, q: r.q, c: r.c, l: [] }); g.c = Math.min(g.c, r.c); 
    for (let i = 2; i < r.p.length; i += 2) { const ax = r.p[i - 2], ay = r.p[i - 1], bx = r.p[i], by_ = r.p[i + 1], L = Math.hypot(bx - ax, by_ - ay); if (L < 12) continue; const x = (ax + bx) / 2, y = (ay + by_) / 2;
      if (x < X0 || x > X1 || y < Y0 || y > Y1 || g.l.some(s => Math.hypot(s[0] - x, s[1] - y) < 200)) continue; g.l.push([x, y, (bx - ax) / L, (by_ - ay) / L]); } }
  for (const g of by.values()) if (g.l.length) M.streets.push(g);
  for (const r of M.r) delete r.q;
  return M;
}
const CELL = 60;
function buildGrid(bs) {
  const g = new Map();
  bs.forEach((b, i) => { let a = 1e9, c = 1e9, d = -1e9, e = -1e9; const r = b.r[0]; for (let j = 0; j < r.length; j += 2) { a = Math.min(a, r[j]); d = Math.max(d, r[j]); c = Math.min(c, r[j + 1]); e = Math.max(e, r[j + 1]); } b.x = [a, c, d, e];
    for (let x = Math.floor(a / CELL); x <= Math.floor(d / CELL); x++) for (let y = Math.floor(c / CELL); y <= Math.floor(e / CELL); y++) { const k = x + ':' + y; let l = g.get(k); if (!l) g.set(k, l = []); l.push(i); } });
  return g;
}
function findAt(bs, g, x, y) { let best = null; for (const i of g.get(Math.floor(x / CELL) + ':' + Math.floor(y / CELL)) || []) { const b = bs[i]; if (inPoly(b.r, x, y) && (!best || b.h > best.h)) best = b; } return best; }

/* ───────── 4. Загрузка карты из интернета (один раз) ───────── */
const SERVERS = ['https://overpass-api.de/api/interpreter', 'https://overpass.private.coffee/api/interpreter', 'https://maps.mail.ru/osm/tools/overpass/api/interpreter'];
const QUERY = `[out:json][timeout:90][bbox:${BOX.join(',')}];(way[building];rel[building];way["building:part"];rel["building:part"];way[highway];way[railway=rail];way[waterway];way[natural];rel[natural];way[leisure];rel[leisure];way[landuse];rel[landuse];way[place=square];way[amenity~"^(parking|fountain)$"];nwr[name][amenity];nwr[name][shop];nwr[name][tourism];nwr[name][historic];nwr[name][office];nwr[name][craft];nwr[name][healthcare];nwr[name][leisure];node[name][railway=station];);out body qt;>;out skel qt;`;
async function getJSON(url, opt, wait, onBytes) {
  const c = new AbortController(); let t = setTimeout(() => c.abort(), wait);
  try {
    const r = await fetch(url, { ...opt, signal: c.signal, credentials: 'omit' }); if (!r.ok) { const e = new Error('HTTP ' + r.status); e.status = r.status; throw e; }
    if (!r.body || !r.body.getReader) return await r.json();
    const rd = r.body.getReader(), dec = new TextDecoder(), out = []; let n = 0;
    for (;;) { clearTimeout(t); t = setTimeout(() => c.abort(), 30000); const { done, value } = await rd.read(); if (done) break; n += value.length; out.push(dec.decode(value, { stream: true })); onBytes && onBytes(n); }
    return JSON.parse(out.join('') + dec.decode());
  } finally { clearTimeout(t); }
}
async function downloadMap(say) {
  let el = null;
  for (let i = 0; i < SERVERS.length && !el; i++) {
    say(`Запрашиваю карту, сервер ${i + 1} из ${SERVERS.length}…`, .04 + i * .03);
    try {
      const d = await getJSON(SERVERS[i], { method: 'POST', headers: { 'Content-Type': 'application/x-www-form-urlencoded' }, body: 'data=' + encodeURIComponent(QUERY) }, 60000, n => say(`Скачано ${(n / 1048576).toFixed(1)} МБ`, Math.min(.75, .1 + n / 2e7)));
      if (d.elements && !d.remark && d.elements.filter(e => e.type === 'way').length > 500) el = d.elements;
    } catch (e) { if (!navigator.onLine) throw new Error('Нет подключения к интернету. Подключитесь и попробуйте ещё раз.'); }
  }
  if (!el) {                                                    // запасной путь: основной сервер OSM, квадратами
    const n = 4, all = new Map(); let k = 0;
    const load = async (s, w, no, e, depth) => {
      let d;
      try { d = await getJSON(`https://api.openstreetmap.org/api/0.6/map.json?bbox=${[w, s, e, no].map(v => v.toFixed(6)).join(',')}`, {}, 60000); }
      catch (er) { if (er.status !== 400 || depth > 2) throw new Error('Сервер карты сейчас не отвечает. Попробуйте ещё раз через несколько минут.');
        const a = (s + no) / 2, b = (w + e) / 2; await load(s, w, a, b, depth + 1); await load(s, b, a, e, depth + 1); await load(a, w, no, b, depth + 1); await load(a, b, no, e, depth + 1); return; }
      for (const x of d.elements) all.set(x.type[0] + x.id, x.type === 'node' ? { type: 'node', id: x.id, lat: x.lat, lon: x.lon, tags: x.tags } : x);
    };
    const dy = (BOX[2] - BOX[0]) / n, dx = (BOX[3] - BOX[1]) / n;
    for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) { say(`Скачиваю участок ${++k} из ${n * n}…`, .1 + .65 * k / (n * n)); await load(BOX[0] + i * dy, BOX[1] + j * dx, BOX[0] + (i + 1) * dy, BOX[1] + (j + 1) * dx, 0); }
    el = [...all.values()];
  }
  say('Строю здания и улицы…', .82); await tick();
  const m = compileOSM(el);
  if (m.b.length < 200) throw new Error('Сервер прислал неполную карту. Попробуйте ещё раз.');
  return m;
}

/* ───────── 5. База данных на телефоне ───────── */
const DB = {
  d: null,
  open() { return new Promise((ok, no) => { const q = indexedDB.open('kentron3d', 1); q.onupgradeneeded = () => { const d = q.result; d.createObjectStore('kv'); d.createObjectStore('objs', { keyPath: 'id' }); d.createObjectStore('photos', { keyPath: 'id' }).createIndex('obj', 'obj'); }; q.onsuccess = () => { this.d = q.result; this.d.onclose = () => { this.d = null; }; ok(); }; q.onerror = () => no(q.error); }); },
  async run(store, mode, f) { if (!this.d) await this.open(); return new Promise((ok, no) => { const t = this.d.transaction(store, mode), q = f(t.objectStore(store)); t.oncomplete = () => ok(q && q.result); t.onerror = t.onabort = () => no(t.error || new Error('Не удалось записать')); }); },
  get(k) { return this.run('kv', 'readonly', s => s.get(k)); },
  set(k, v) { return this.run('kv', 'readwrite', s => s.put(v, k)); },
};
const S = { map: null, objs: [], types: [], floors: {}, set: { theme: 'auto', shadow: true, labels: true, poi: true, mine: true, vis: true }, only: new Set(), tags: new Set(), photo: false, contact: false };
const saveSet = () => DB.set('settings', S.set).catch(() => { });

/* ───────── 6. Отрисовка WebGL ───────── */
const $ = s => document.querySelector(s), glc = $('#gl'), ovc = $('#ov'), ctx = ovc.getContext('2d');
let gl, P1, P2, W = 1, H = 1, DPR = 1, dark = false, dirty = true;
const hex = h => [parseInt(h.slice(1, 3), 16) / 255, parseInt(h.slice(3, 5), 16) / 255, parseInt(h.slice(5, 7), 16) / 255];
// 0 земля 1 парк 2 лес 3 площадка 4 вода 5 площадь 6 кайма дорог 7 улица 8 главная 9 дорожка 10 рельсы 11.. туф 17 общественные 18 храмы
const PAL_L = ['#efe6dc', '#c9dcae', '#b4cf9a', '#a9cfa4', '#8fc3dd', '#f7f0e6', '#d8c7b8', '#ffffff', '#ffe2a6', '#fbf7f1', '#a89a92', '#eab8a0', '#e3a892', '#efc9ae', '#dfb3a6', '#f0d3bd', '#e8c0b0', '#d99a83', '#c98a78'].map(hex);
const PAL_D = ['#1b171d', '#23332a', '#1f3027', '#2a4136', '#1c3b52', '#2a242b', '#120f14', '#3b333c', '#6a4d3a', '#2f2930', '#4c4249', '#6b4a47', '#5f4243', '#75544c', '#5d4549', '#785c54', '#69504e', '#8a5a4c', '#94604f'].map(hex);
const PF_L = new Float32Array(PAL_L.flat()), PF_D = new Float32Array(PAL_D.flat());
const SKY_L = hex('#dfe9ee'), SKY_D = hex('#0f0c14');
const SUN = (() => { const v = [-.45, -.62, .75], l = Math.hypot(...v); return v.map(a => a / l); })();
const GV = `#version 300 es
precision highp float;precision highp int;in vec2 aP;in vec2 aN;in vec4 aC;in float aM;uniform mat4 uVP;uniform float uPx;uniform vec3 uPal[19];uniform int uMode;out vec4 vC;out vec2 vP;
void main(){vec4 c=uVP*vec4(aP,0.,1.);float L=length(aN);vec2 p=aP;if(L>0.)p+=aN*max(1.,aM*uPx*c.w/L);vC=uMode==1?aC:vec4(uPal[int(aC.r*255.+.5)],aC.a);vP=p;gl_Position=uVP*vec4(p,0.,1.);}`;
const GF = `#version 300 es
precision highp float;precision highp int;in vec4 vC;in vec2 vP;uniform vec3 uSky,uEye;uniform vec2 uFog;uniform float uA;out vec4 o;void main(){o=vec4(mix(vC.rgb,uSky,smoothstep(uFog.x,uFog.y,distance(uEye,vec3(vP,0.)))),vC.a*uA);}`;
const BV = `#version 300 es
precision highp float;precision highp int;in vec4 aP;in vec4 aC;in vec3 aN;uniform mat4 uVP;uniform vec3 uPal[19];uniform int uMode;uniform vec3 uSun;uniform vec4 uHi;out vec3 vC,vN,vW;out float vU,vF,vR;
void main(){vec3 p=aP.xyz;if(uMode==1)p=vec3(p.xy-uSun.xy/uSun.z*p.z,.0);vC=uMode==2?uHi.rgb:uPal[int(aC.r*255.+.5)]*(.93+.14*aC.b);vN=aN;vW=p;vU=aP.w;vF=aC.g*255.;vR=aC.b;gl_Position=uVP*vec4(p,1.);if(uMode==2)gl_Position.z-=.0004*gl_Position.w;}`;
const BF = `#version 300 es
precision highp float;precision highp int;in vec3 vC,vN,vW;in float vU,vF,vR;uniform int uMode;uniform vec3 uSun,uSky,uEye;uniform vec2 uFog;uniform float uDark;out vec4 o;
float hs(vec2 p){return fract(sin(dot(p,vec2(12.9898,78.233)))*43758.5453);}
void main(){if(uMode==1){o=vec4(uDark>.5?vec3(0.):vec3(.32,.2,.24),uDark>.5?.38:.2);return;}
vec3 n=normalize(vN);float k=max(dot(n,uSun),0.);vec3 c=vC*(uDark>.5?.72+.42*k:.74+.36*k);
if(n.z<.5&&vF>.5){vec2 f=vec2(vU/3.,vW.z/3.2),d=fwidth(f),g=fract(f);float det=1.-smoothstep(.22,.55,max(d.x,d.y));
vec2 m=smoothstep(vec2(.24,.28)-d,vec2(.24,.28)+d,g)*(1.-smoothstep(vec2(.76,.8)-d,vec2(.76,.8)+d,g));float w=m.x*m.y*det;
if(uDark>.5){float lit=step(.72,hs(floor(f)+floor(vR*255.)));c=mix(c,mix(vec3(.13,.12,.18),vec3(1.,.76,.42),lit),w*.85);}else c=mix(c,vec3(.36,.40,.48),w*.55);}
if(n.z<.5)c*=mix(.8,1.,smoothstep(0.,10.,vW.z));
o=vec4(mix(c,uSky,smoothstep(uFog.x,uFog.y,distance(uEye,vW))),1.);}`;
function prog(v, f, at) {
  const p = gl.createProgram(); for (const [k, s] of [[gl.VERTEX_SHADER, v], [gl.FRAGMENT_SHADER, f]]) { const h = gl.createShader(k); gl.shaderSource(h, s); gl.compileShader(h); if (!gl.getShaderParameter(h, gl.COMPILE_STATUS) && !gl.isContextLost()) throw new Error(gl.getShaderInfoLog(h)); gl.attachShader(p, h); }
  at.forEach((a, i) => gl.bindAttribLocation(p, i, a)); gl.linkProgram(p); if (!gl.getProgramParameter(p, gl.LINK_STATUS) && !gl.isContextLost()) throw new Error(gl.getProgramInfoLog(p)); const u = {}, n = gl.getProgramParameter(p, gl.ACTIVE_UNIFORMS) || 0;
  for (let i = 0; i < n; i++) { const q = gl.getActiveUniform(p, i).name.replace('[0]', ''); u[q] = gl.getUniformLocation(p, q); } return { p, u };
}
// Растущий буфер: 24 байта на вершину
class Mesh {
  constructor(n = 256) { this.ab = new ArrayBuffer(n * 24); this.f = new Float32Array(this.ab); this.b = new Uint8Array(this.ab); this.n = 0; this.i = []; }
  grow() { const o = this.b; this.ab = new ArrayBuffer(this.ab.byteLength * 2); this.f = new Float32Array(this.ab); this.b = new Uint8Array(this.ab); this.b.set(o); }
  g(x, y, nx, ny, r, g, b, a, m) { if ((this.n + 1) * 24 > this.ab.byteLength) this.grow(); const f = this.n * 6, k = this.n * 24 + 16; this.f[f] = x; this.f[f + 1] = y; this.f[f + 2] = nx; this.f[f + 3] = ny; this.b[k] = r; this.b[k + 1] = g; this.b[k + 2] = b; this.b[k + 3] = a; this.f[f + 5] = m; return this.n++; }
  v(x, y, z, u, c, fl, hs, nx, ny, nz) { if ((this.n + 1) * 24 > this.ab.byteLength) this.grow(); const f = this.n * 6, k = this.n * 24 + 16; this.f[f] = x; this.f[f + 1] = y; this.f[f + 2] = z; this.f[f + 3] = u; this.b[k] = c; this.b[k + 1] = fl; this.b[k + 2] = hs; this.b[k + 4] = nx * 127; this.b[k + 5] = ny * 127; this.b[k + 6] = nz * 127; return this.n++; }
}
function upload(m, ground, old) {
  if (old) { gl.deleteVertexArray(old.va); gl.deleteBuffer(old.vb); gl.deleteBuffer(old.ib); }
  const va = gl.createVertexArray(), vb = gl.createBuffer(), ib = gl.createBuffer(); gl.bindVertexArray(va);
  gl.bindBuffer(gl.ARRAY_BUFFER, vb); gl.bufferData(gl.ARRAY_BUFFER, m.b.subarray(0, m.n * 24), gl.STATIC_DRAW);
  gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, ib); gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, new Uint32Array(m.i), gl.STATIC_DRAW);
  const A = (i, n, t, nz, o) => { gl.enableVertexAttribArray(i); gl.vertexAttribPointer(i, n, t, nz, 24, o); };
  if (ground) { A(0, 2, gl.FLOAT, false, 0); A(1, 2, gl.FLOAT, false, 8); A(2, 4, gl.UNSIGNED_BYTE, true, 16); A(3, 1, gl.FLOAT, false, 20); }
  else { A(0, 4, gl.FLOAT, false, 0); A(1, 4, gl.UNSIGNED_BYTE, true, 16); A(2, 3, gl.BYTE, true, 20); }
  gl.bindVertexArray(null); return { va, vb, ib, n: m.i.length };
}
const DISC = [...Array(10)].map((_, i) => [Math.cos(i * Math.PI / 5), Math.sin(i * Math.PI / 5)]);
function addLine(m, p, hw, col, minPx, round, closed) {
  const n = p.length / 2;
  for (let i = 0; i < n - (closed ? 0 : 1); i++) {
    const j = (i + 1) % n, ax = p[2 * i], ay = p[2 * i + 1], bx = p[2 * j], by = p[2 * j + 1], L = Math.hypot(bx - ax, by - ay); if (L < .05) continue;
    const nx = -(by - ay) / L * hw, ny = (bx - ax) / L * hw, a = m.g(ax, ay, nx, ny, ...col, minPx); m.g(ax, ay, -nx, -ny, ...col, minPx); m.g(bx, by, nx, ny, ...col, minPx); m.g(bx, by, -nx, -ny, ...col, minPx); m.i.push(a, a + 1, a + 2, a + 2, a + 1, a + 3);
  }
  if (round) for (let i = 0; i < n; i++) { const c = m.g(p[2 * i], p[2 * i + 1], 0, 0, ...col, 0); for (const d of DISC) m.g(p[2 * i], p[2 * i + 1], d[0] * hw, d[1] * hw, ...col, minPx); for (let k = 0; k < 10; k++) m.i.push(c, c + 1 + k, c + 1 + (k + 1) % 10); }
}
function addPoly(m, rs, col) { const { v, t } = triangulate(rs), b = m.n; for (let i = 0; i < v.length; i += 2) m.g(v[i], v[i + 1], 0, 0, ...col, 0); for (const i of t) m.i.push(b + i); }
let GB, DB2, DR, CH = [], HI = null, GRID = null;
const hashId = s => { let h = 7; for (let i = 0; i < s.length; i++) h = (h * 31 + s.charCodeAt(i)) >>> 0; return h; };
const heightOf = b => S.floors[b.id] ? S.floors[b.id] * FLOOR + 1 : b.h;
function addBuilding(m, b) {
  const H0 = heightOf(b), h = b.rf ? Math.max(b.m + .5, H0 - b.rh) : H0, z = b.m, hs = hashId(b.of || b.id), c = b.sp ? 16 + b.sp : 11 + hs % 6, r8 = (hs >>> 8) & 255, fl = b.sp === 2 || h < 3.4 ? 0 : 1;
  for (const r of b.r) for (let i = 0, n = r.length; i < n; i += 2) {
    const j = (i + 2) % n, ax = r[i], ay = r[i + 1], bx = r[j], by = r[j + 1], L = Math.hypot(bx - ax, by - ay); if (L < .05) continue;
    const nx = (by - ay) / L, ny = -(bx - ax) / L, u = L < 2.4 ? 0 : 3 * Math.max(1, Math.round(L / 3)), f = L < 2.4 ? 0 : fl;
    const a = m.v(ax, ay, z, 0, c, f, r8, nx, ny, 0); m.v(bx, by, z, u, c, f, r8, nx, ny, 0); m.v(ax, ay, h, 0, c, f, r8, nx, ny, 0); m.v(bx, by, h, u, c, f, r8, nx, ny, 0); m.i.push(a, a + 1, a + 2, a + 2, a + 1, a + 3);
  }
  if (b.rf) {                                                        // шатёр или купол
    const r = b.r[0], n = r.length / 2, [cx, cy] = b.c, St = b.rf === 'd' ? 5 : 1; let prev = null;
    for (let s = 0; s <= St; s++) { const q = b.rf === 'd' ? Math.cos(s / St * Math.PI / 2) : 1 - s, zz = h + b.rh * (b.rf === 'd' ? Math.sin(s / St * Math.PI / 2) : s), a = m.n;
      for (let i = 0; i < n; i++) { const dx = r[2 * i] - cx, dy = r[2 * i + 1] - cy, L = Math.hypot(dx, dy) || 1, e = b.rf === 'd' ? q : .7; m.v(cx + dx * q, cy + dy * q, zz, 0, c, 0, r8, dx / L * e, dy / L * e, Math.sqrt(1 - e * e)); }
      if (prev != null) for (let i = 0; i < n; i++) { const j = (i + 1) % n; m.i.push(prev + i, prev + j, a + i, a + i, prev + j, a + j); } prev = a; }
  } else { const { v, t } = triangulate(b.r), a = m.n; for (let i = 0; i < v.length; i += 2) m.v(v[i], v[i + 1], h, 0, c, 0, r8, 0, 0, 1); for (const i of t) m.i.push(a + i); }
}
function buildGround() {
  const m = new Mesh(60000), Q = 25000, pc = i => [i, 0, 0, 255];
  m.g(-Q, -Q, 0, 0, ...pc(0), 0); m.g(Q, -Q, 0, 0, ...pc(0), 0); m.g(Q, Q, 0, 0, ...pc(0), 0); m.g(-Q, Q, 0, 0, ...pc(0), 0); m.i.push(0, 1, 2, 0, 2, 3);
  for (const k of [0, 1, 2, 4, 3]) for (const g of S.map.g) if (g.k === k) addPoly(m, g.r, pc([1, 2, 3, 4, 5][k]));
  const R = S.map.r;
  for (const r of R) if (r.c === 7) addLine(m, r.p, r.w / 2, pc(4), 1, true);
  for (const r of R) if (r.c === 5) addLine(m, r.p, r.w / 2, pc(9), .35, false);
  for (const r of R) if (r.c < 5 && r.c !== 3) addLine(m, r.p, r.w / 2 + .7, pc(6), r.c < 2 ? 1.6 : r.c === 2 ? 1 : .5, r.c < 3);
  for (const c of [4, 3, 2, 1, 0]) for (const r of R) if (r.c === c) addLine(m, r.p, r.w / 2, pc(c === 0 ? 8 : c === 3 ? 5 : 7), c < 2 ? 1 : c === 2 ? .55 : .3, true);
  for (const r of R) if (r.c === 6) addLine(m, r.p, .8, pc(10), .6, false);
  GB = upload(m, true, GB);
}
const CZ = 400; let CELLS = new Map();
const cellKey = b => Math.floor(b.c[0] / CZ) + ':' + Math.floor(b.c[1] / CZ);
function buildCell(k) {
  const c = CELLS.get(k), m = new Mesh(8192), a = [1e9, 1e9, 0, -1e9, -1e9]; for (const b of c.l) { addBuilding(m, b); a[0] = Math.min(a[0], b.x[0]); a[1] = Math.min(a[1], b.x[1]); a[3] = Math.max(a[3], b.x[2]); a[4] = Math.max(a[4], b.x[3]); a[2] = Math.max(a[2], heightOf(b)); }
  c.g = upload(m, false, c.g); c.a = a;
}
function buildCity() {
  for (const c of CELLS.values()) if (c.g) { gl.deleteVertexArray(c.g.va); gl.deleteBuffer(c.g.vb); gl.deleteBuffer(c.g.ib); }
  CELLS = new Map(); for (const b of S.map.b) { if (b.hid) continue; const k = cellKey(b); let c = CELLS.get(k); if (!c) CELLS.set(k, c = { l: [], g: null, a: null }); c.l.push(b); }
  for (const k of CELLS.keys()) buildCell(k); CH = [...CELLS.values()];
}
const rgb = (h, a) => [...hex(h).map(v => Math.round(v * 255)), Math.round(a * 255)];
function sectorRing(o) { const [x, y] = o.xy, d = o.dir || 0, w = o.fov || 70, R = o.range || 40, r = [x, y], n = Math.max(6, Math.ceil(w / 6)); for (let i = 0; i <= n; i++) { const a = (d + w / 2 - w * i / n) * Math.PI / 180; r.push(x + Math.sin(a) * R, y + Math.cos(a) * R); } return r; }
/* Что камера видит на уровне земли. Между соседними углами домов картина по лучу не меняется, поэтому область строится точно, без шага сетки. */
const VIS = new WeakMap(); let FV = 0;
function rayGaps(ax, ay, a, H1, R, bs) {                             // закрытые отрезки вдоль луча [от, до]
  const dx = Math.sin(a), dy = Math.cos(a), out = [];
  for (const b of bs) {
    const t = []; for (const r of b.r) for (let i = 0, n = r.length; i < n; i += 2) { const j = (i + 2) % n, vx = r[j] - r[i], vy = r[j + 1] - r[i + 1], q = dx * vy - dy * vx; if (Math.abs(q) < 1e-12) continue; const wx = r[i] - ax, wy = r[i + 1] - ay, d = (wx * vy - wy * vx) / q, k = (wx * dy - wy * dx) / q; if (d > 0 && k >= 0 && k < 1) t.push(d); }
    if (!t.length) continue; t.sort((x, y) => x - y); if (t.length % 2) t.unshift(0); const hb = heightOf(b), lo = b.m || 0;
    for (let i = 0; i < t.length; i += 2) { const d1 = t[i], d2 = t[i + 1]; if (d1 > R) break; if (lo <= 0) out.push([d1, d2]); if (lo >= H1) continue;   // под аркой и навесом видно
      const from = Math.max(lo > 0 ? d1 / (1 - lo / H1) : d2, d1), to = hb >= H1 ? Infinity : d2 * H1 / (H1 - hb); if (to > from) out.push([from, to]); }
  }
  out.sort((x, y) => x[0] - y[0]); const g = []; for (const e of out) { const l = g[g.length - 1]; if (l && e[0] <= l[1] + .01) l[1] = Math.max(l[1], e[1]); else g.push([e[0], e[1]]); } return g;
}
const openSpans = (g, R) => { const o = []; let p = 0; for (const [a, b] of g) { if (a > p + .02) o.push([p, Math.min(a, R)]); p = Math.max(p, b); if (p >= R) break; } if (p < R) o.push([p, R]); return o; };
function camVis(o) {
  const H1 = Math.max(1, o.height || 4), R = o.range || 40, W1 = Math.min(360, o.fov || 70), key = [o.xy, H1, R, W1, o.dir, FV, S.map.date].join(); let v = VIS.get(o); if (v && v.key === key) return v;
  let [x, y] = o.xy, inside = false; const near = new Set(); for (let i = Math.floor((x - R) / CELL); i <= Math.floor((x + R) / CELL); i++) for (let j = Math.floor((y - R) / CELL); j <= Math.floor((y + R) / CELL); j++) for (const k of GRID.get(i + ':' + j) || []) { const b = S.map.b[k]; if (!b.hid) near.add(b); }
  let bs = [...near]; const edge = b => { let e = null; for (const q of b.r) for (let i = 0, n = q.length; i < n; i += 2) { const j = (i + 2) % n, vx = q[j] - q[i], vy = q[j + 1] - q[i + 1], L = Math.hypot(vx, vy) || 1, k = clamp(((x - q[i]) * vx + (y - q[i + 1]) * vy) / (L * L), 0, 1), px = q[i] + vx * k, py = q[i + 1] + vy * k, d = Math.hypot(x - px, y - py); if (!e || d < e.d) e = { d, x: px + vy / L * .12, y: py - vx / L * .12 }; } return e; };
  for (const b of bs.slice()) {                                      // камера на стене, на крыше или внутри дома
    const inn = inPoly(b.r, x, y), e = inn || (x > b.x[0] - 1 && x < b.x[2] + 1 && y > b.x[1] - 1 && y < b.x[3] + 1) ? edge(b) : null; if (!e || (!inn && e.d > .6)) continue;
    if (H1 >= heightOf(b) - .6 || (b.m || 0) >= H1) bs = bs.filter(q => q !== b); else if (e.d <= 3) { x = e.x; y = e.y; } else { inside = true; bs = bs.filter(q => q !== b); }
  }
  const c = (o.dir || 0) * Math.PI / 180, w = W1 * Math.PI / 360, A = []; for (let i = 0, n = Math.ceil(W1 / 3); i <= n; i++) A.push(-w + 2 * w * i / n);
  for (const b of bs) for (const q of b.r) for (let i = 0; i < q.length; i += 2) { if (Math.hypot(q[i] - x, q[i + 1] - y) > R + 80) continue; let d = Math.atan2(q[i] - x, q[i + 1] - y) - c; d -= Math.round(d / (2 * Math.PI)) * 2 * Math.PI; if (d > -w && d < w) A.push(d); }
  A.sort((a, b) => a - b); const quads = [], E = 1e-6, by = new Map(); let vis = 0;
  for (let i = 0; i + 1 < A.length; i++) {
    const a = A[i], b = A[i + 1]; if (b - a < 4 * E) continue; let P = openSpans(rayGaps(x, y, c + a + E, H1, R, bs), R), Q = openSpans(rayGaps(x, y, c + b - E, H1, R, bs), R); if (P.length !== Q.length) P = Q = openSpans(rayGaps(x, y, c + (a + b) / 2, H1, R, bs), R);
    P.forEach((u, k) => { const z = Q[k], s1 = Math.sin(c + a), c1 = Math.cos(c + a), s2 = Math.sin(c + b), c2 = Math.cos(c + b); quads.push([x + s1 * u[0], y + c1 * u[0], x + s1 * u[1], y + c1 * u[1], x + s2 * z[1], y + c2 * z[1], x + s2 * z[0], y + c2 * z[0]]); vis += Math.sin(b - a) / 2 * (u[1] * z[1] - u[0] * z[0]); });
  }
  let full = 0; for (let i = 0; i + 1 < A.length; i++) full += Math.sin(A[i + 1] - A[i]) / 2 * R * R;
  if (vis < full * .995) for (const b of bs) { const d = Math.atan2(b.c[0] - x, b.c[1] - y) - c, q = d - Math.round(d / (2 * Math.PI)) * 2 * Math.PI, L = Math.hypot(b.c[0] - x, b.c[1] - y); if (Math.abs(q) < w && L < R + 10) by.set(b, L); }
  v = { key, quads, x, y, bs, H1, R, c, w, inside, area: vis, share: full ? Math.min(1, vis / full) : 1, by: [...by].sort((a, b) => a[1] - b[1]).map(e => e[0]) }; VIS.set(o, v); return v;
}
function sees(o, x, y) { const v = camVis(o), D = Math.hypot(x - v.x, y - v.y); if (D > v.R) return false; let d = Math.atan2(x - v.x, y - v.y) - v.c; d -= Math.round(d / (2 * Math.PI)) * 2 * Math.PI; if (Math.abs(d) > v.w + 1e-9) return false; return S.set.vis === false || !rayGaps(v.x, v.y, v.c + d, v.H1, v.R, v.bs).some(([a, b]) => D > a && D < b); }
function addShape(m, o, sel) {
  const c = colorOf(o);
  if (o.pts && typeOf(o).geom === 'poly' && o.pts.length >= 6) { addPoly(m, orient([o.pts]), rgb(c, sel ? .42 : .26)); addLine(m, o.pts, .8, rgb(c, 1), sel ? 2 : 1.3, true, true); }
  else if (o.pts && o.pts.length >= 4) { addLine(m, o.pts, 1.6, rgb('#ffffff', .9), sel ? 4.2 : 3.2, true); addLine(m, o.pts, 1.1, rgb(c, 1), sel ? 3 : 2.1, true); }
  if (o.type === 'camera' && o.xy) { const r = sectorRing(o); if (o.fov >= 355) r.splice(0, 2); if (S.set.vis === false || !GRID) addPoly(m, orient([r]), rgb(c, sel ? .42 : .24));
    else { addPoly(m, orient([r]), rgb(c, sel ? .12 : .06)); const k = rgb(c, sel ? .42 : .26); for (const q of camVis(o).quads) { const i = m.g(q[0], q[1], 0, 0, ...k, 0); m.g(q[2], q[3], 0, 0, ...k, 0); m.g(q[4], q[5], 0, 0, ...k, 0); m.g(q[6], q[7], 0, 0, ...k, 0); m.i.push(i, i + 1, i + 2, i, i + 2, i + 3); } }
    addLine(m, r, .35, rgb(c, sel ? .9 : .6), sel ? 1.3 : .8, false, true); }
}
function buildShapes() {
  if (!gl || !S.map) return; let m = new Mesh();
  for (const o of visible()) if (!UI.draft || UI.draft.id !== o.id) addShape(m, o, UI.sel === o.id);
  DB2 = upload(m, true, DB2); m = new Mesh();
  if (UI.draft) addShape(m, UI.draft, true);
  if (UI.draw && UI.draw.pts.length) { const p = UI.draw.pts, c = UI.draw.color; if (UI.draw.geom === 'poly' && p.length >= 6) addPoly(m, orient([p]), rgb(c, .28)); if (p.length >= 4) addLine(m, p, .8, rgb(c, 1), 1.8, true, UI.draw.geom === 'poly' && p.length >= 6); for (let i = 0; i < p.length; i += 2) addLine(m, [p[i], p[i + 1], p[i] + .1, p[i + 1]], 1, rgb(c, 1), 4.5, true); }
  DR = upload(m, true, DR); relabel();
}
function highlight(b) { if (HI) { gl.deleteVertexArray(HI.va); gl.deleteBuffer(HI.vb); gl.deleteBuffer(HI.ib); HI = null; } if (b) { const m = new Mesh(); for (const p of b.hid ? S.map.b.filter(p => p.of === b.id) : [b]) addBuilding(m, p); HI = upload(m, false); } dirty = true; }
function initGL() {
  gl = glc.getContext('webgl2', { antialias: true, stencil: true, alpha: false, powerPreference: 'high-performance' }); if (!gl) return false;
  P1 = prog(GV, GF, ['aP', 'aN', 'aC', 'aM']); P2 = prog(BV, BF, ['aP', 'aC', 'aN']); GB = DB2 = DR = HI = null; CH = []; CELLS = new Map(); gl.blendFunc(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA); return true;
}
glc.addEventListener('webglcontextlost', e => { e.preventDefault(); gl = null; });
glc.addEventListener('webglcontextrestored', () => { if (initGL() && S.map) { buildGround(); buildCity(); buildShapes(); } });

/* ───────── 7. Камера и жесты ───────── */
const FOV = 36 * Math.PI / 180, TAN = Math.tan(FOV / 2), MAXP = 1.22;
const C = { x: 0, y: -250, d: 1500, b: -.35, p: .92 };
let V = null;
const mul = (a, b) => { const o = new Float32Array(16); for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) { let s = 0; for (let k = 0; k < 4; k++) s += a[k * 4 + j] * b[i * 4 + k]; o[i * 4 + j] = s; } return o; };
function setCam() {
  C.x = clamp(C.x, X0, X1); C.y = clamp(C.y, Y0, Y1); C.d = clamp(C.d, 90, 7500); C.p = clamp(C.p, 0, MAXP);
  const sb = Math.sin(C.b), cb = Math.cos(C.b), sp = Math.sin(C.p), cp = Math.cos(C.p);
  const f = [sb * sp, cb * sp, -cp], r = [cb, -sb, 0], u = [sb * cp, cb * cp, sp], e = [C.x - f[0] * C.d, C.y - f[1] * C.d, C.d * cp], as = W / H, n = Math.max(2, C.d * .08), F = C.d * 3 + 16000;
  const dt = a => -(a[0] * e[0] + a[1] * e[1] + a[2] * e[2]);
  const view = [r[0], u[0], -f[0], 0, r[1], u[1], -f[1], 0, r[2], u[2], -f[2], 0, dt(r), dt(u), -dt(f), 1], pr = [1 / (TAN * as), 0, 0, 0, 0, 1 / TAN, 0, 0, 0, 0, -(F + n) / (F - n), -1, 0, 0, -2 * F * n / (F - n), 0];
  V = { f, r, u, e, as, m: mul(pr, view) }; dirty = true;
}
function project(x, y, z) { const m = V.m, w = m[3] * x + m[7] * y + m[11] * z + m[15]; if (w < 1) return null; return [((m[0] * x + m[4] * y + m[8] * z + m[12]) / w * .5 + .5) * W, (.5 - (m[1] * x + m[5] * y + m[9] * z + m[13]) / w * .5) * H, w]; }
function rayAt(sx, sy) { const a = (sx / W * 2 - 1) * TAN * V.as, b = (1 - sy / H * 2) * TAN; return [0, 1, 2].map(i => V.f[i] + V.r[i] * a + V.u[i] * b); }
function groundAt(sx, sy, far = 12) { const d = rayAt(sx, sy); if (d[2] > -.02) return null; const t = -V.e[2] / d[2]; if (t > C.d * far) return null; return [V.e[0] + d[0] * t, V.e[1] + d[1] * t, t]; }
function pickBuilding(sx, sy) {
  const d = rayAt(sx, sy), e = V.e; let best = null, bt = Infinity;
  for (const b of S.map.b) { if (b.hid) continue; const h = heightOf(b); let a = 0, c = 1e9; const lo = [b.x[0], b.x[1], b.m], hi = [b.x[2], b.x[3], h]; let ok = true;
    for (let i = 0; i < 3 && ok; i++) { if (Math.abs(d[i]) < 1e-9) { ok = e[i] >= lo[i] && e[i] <= hi[i]; continue; } let p = (lo[i] - e[i]) / d[i], q = (hi[i] - e[i]) / d[i]; if (p > q) [p, q] = [q, p]; a = Math.max(a, p); c = Math.min(c, q); ok = a <= c; }
    if (!ok || a >= bt) continue;
    if (d[2] < 0 && e[2] > h) { const t = (h - e[2]) / d[2]; if (t > 0 && t < bt && inPoly(b.r, e[0] + d[0] * t, e[1] + d[1] * t)) { bt = t; best = b; } }
    for (const r of b.r) for (let i = 0, n = r.length; i < n; i += 2) { const j = (i + 2) % n, vx = r[j] - r[i], vy = r[j + 1] - r[i + 1], q = d[0] * vy - d[1] * vx; if (Math.abs(q) < 1e-9) continue; const wx = r[i] - e[0], wy = r[i + 1] - e[1], t = (wx * vy - wy * vx) / q, s = (wx * d[1] - wy * d[0]) / q; if (t > 0 && t < bt && s >= 0 && s <= 1) { const z = e[2] + d[2] * t; if (z >= b.m && z <= h) { bt = t; best = b; } } }
  }
  if (!best) return null; const o = best.of ? S.map.b.find(b => b.id === best.of) || best : best;
  return { b: o, x: e[0] + d[0] * bt, y: e[1] + d[1] * bt, z: e[2] + d[2] * bt };
}
let anim = null; const calm = matchMedia('(prefers-reduced-motion:reduce)');
function fly(to, ms = 700, sy) {                                     // sy — доля высоты экрана, где должна оказаться точка
  const a = { ...C }, z = { ...C, ...(anim && anim.z ? { p: anim.z.p, b: anim.z.b } : {}), ...to }, top = to.z || 0; delete z.z;
  if (sy != null) { const keep = { ...C }; Object.assign(C, z); setCam(); const r = rayAt(W / 2, H * sy), t = (top - V.e[2]) / r[2], g = r[2] < -.02 && t > 0 && [V.e[0] + r[0] * t, V.e[1] + r[1] * t]; if (g) { z.x += to.x - g[0]; z.y += to.y - g[1]; } Object.assign(C, keep); setCam(); }
  let db = z.b - a.b; db -= Math.round(db / (2 * Math.PI)) * 2 * Math.PI; if (calm.matches) ms = 0;
  const t0 = performance.now(), hop = Math.min(1.2, Math.hypot(z.x - a.x, z.y - a.y) / 3000);
  anim = t => { const k = ms ? clamp((t - t0) / ms, 0, 1) : 1, e = k < .5 ? 4 * k * k * k : 1 - Math.pow(-2 * k + 2, 3) / 2; C.x = a.x + (z.x - a.x) * e; C.y = a.y + (z.y - a.y) * e; C.d = Math.exp(Math.log(a.d) + (Math.log(z.d) - Math.log(a.d)) * e) * (1 + hop * Math.sin(Math.PI * e)); C.b = a.b + db * e; C.p = a.p + (z.p - a.p) * e; setCam(); if (k === 1) anim = null; }; anim.z = z;
}
const pts = new Map(); let G = null, vel = null, lastTap = 0, longT = 0;
const mid = () => { const [a, b] = [...pts.values()]; return { x: (a.x + b.x) / 2, y: (a.y + b.y) / 2, d: Math.hypot(a.x - b.x, a.y - b.y), a: Math.atan2(b.y - a.y, b.x - a.x) }; };
function dragTo(x0, y0, x1, y1) {
  const a = groundAt(x0, y0, 3), b = groundAt(x1, y1, 3); let dx, dy;
  if (a && b) { dx = a[0] - b[0]; dy = a[1] - b[1]; } else { const k = C.d * 2 * TAN / H * 2, px = (x0 - x1) * k, py = (y1 - y0) * k, s = Math.sin(C.b), c = Math.cos(C.b); dx = px * c + py * s; dy = -px * s + py * c; }
  C.x += dx; C.y += dy; return [dx, dy];
}
glc.addEventListener('pointerdown', e => {
  glc.setPointerCapture(e.pointerId); pts.set(e.pointerId, { x: e.clientX, y: e.clientY }); anim = null; vel = null; clearTimeout(longT); document.activeElement && document.activeElement.blur && document.activeElement.blur();
  if (pts.size === 1) { G = { x: e.clientX, y: e.clientY, sx: e.clientX, sy: e.clientY, t: performance.now(), moved: false, rot: e.button === 2 || e.ctrlKey }; const g = G; longT = setTimeout(() => { if (G === g && !g.moved && pts.size === 1) { g.moved = true; UI.long(g.x, g.y); } }, 550); }
  else if (pts.size === 2) G = { two: true, m0: mid(), m: mid(), mode: '', moved: true, tw: false, y: [...pts.values()].map(p => p.y) };
});
glc.addEventListener('pointermove', e => {
  const p = pts.get(e.pointerId); if (!p || !G) return; const ox = p.x, oy = p.y; p.x = e.clientX; p.y = e.clientY;
  if (pts.size === 1 && !G.two) {
    if (!G.moved && Math.hypot(p.x - G.sx, p.y - G.sy) < 8) return; if (!G.moved) { G.moved = true; clearTimeout(longT); }
    if (G.rot) { C.b += (p.x - ox) * .006; C.p -= (p.y - oy) * .005; } else { const t = performance.now(), d = dragTo(G.x, G.y, p.x, p.y), dt = Math.max(8, t - (G.lt || t - 16)); vel = [d[0] / dt, d[1] / dt, t]; G.lt = t; }
    G.x = p.x; G.y = p.y; setCam();
  } else if (pts.size === 2 && G.two) {
    const m = mid(), o = G.m; if (!G.mode) { const dd = Math.abs(m.d - G.m0.d), my = m.y - G.m0.y, ys = [...pts.values()].map(q => q.y), d1 = ys[0] - G.y[0], d2 = ys[1] - G.y[1]; if (d1 * d2 > 0 && Math.min(Math.abs(d1), Math.abs(d2)) > 9 && dd < 14 && Math.abs(my) > Math.abs(m.x - G.m0.x)) G.mode = 'tilt'; else if (dd > 14 || Math.abs(m.a - G.m0.a) > .12 || Math.hypot(m.x - G.m0.x, my) > 34) G.mode = 'zoom'; else return; G.m = m; return; }
    if (G.mode === 'tilt') C.p -= (m.y - o.y) * .006;
    else {
      const g = groundAt(o.x, o.y, 6); let da = m.a - o.a; if (da > Math.PI) da -= 2 * Math.PI; if (da < -Math.PI) da += 2 * Math.PI; G.ra = (G.ra || 0) + da;
      if (Math.abs(G.ra) > .16) G.tw = true; C.d = clamp(C.d * o.d / Math.max(20, m.d), 90, 7500); if (G.tw) C.b -= da; setCam();
      const h = g && groundAt(m.x, m.y, 6); if (h) { C.x += g[0] - h[0]; C.y += g[1] - h[1]; }
    }
    G.m = m; setCam();
  }
});
const up = e => {
  if (!pts.has(e.pointerId)) return; pts.delete(e.pointerId); clearTimeout(longT);
  if (e.type === 'pointerup' && G && !G.moved && !pts.size) {
    const t = performance.now(), x = e.clientX, y = e.clientY;
    if (UI.draw) UI.tap(x, y);
    else if (t - lastTap < 280 && Math.hypot(x - UI.tx, y - UI.ty) < 40) { clearTimeout(UI.tt); lastTap = 0; const g = groundAt(x, y); if (g) fly({ x: C.x + (g[0] - C.x) * .5, y: C.y + (g[1] - C.y) * .5, d: C.d * .5 }, 300); }
    else { lastTap = t; UI.tx = x; UI.ty = y; UI.tt = setTimeout(() => UI.tap(x, y), 290); }
  }
  if (pts.size === 1) { const p = [...pts.values()][0]; G = { x: p.x, y: p.y, sx: p.x, sy: p.y, moved: true }; vel = null; } else if (!pts.size) { if (vel && performance.now() - vel[2] > 60) vel = null; G = null; }
};
glc.addEventListener('pointerup', up); glc.addEventListener('pointercancel', up);
glc.addEventListener('contextmenu', e => e.preventDefault());
glc.addEventListener('wheel', e => { e.preventDefault(); const g = groundAt(e.clientX, e.clientY, 6); C.d *= Math.exp(e.deltaY * .0015); setCam(); const h = g && groundAt(e.clientX, e.clientY, 6); if (h) { C.x += g[0] - h[0]; C.y += g[1] - h[1]; setCam(); } }, { passive: false });
for (const t of ['gesturestart', 'gesturechange']) document.addEventListener(t, e => e.preventDefault());
let QUAL = 2;
function resize() { DPR = Math.min(QUAL, devicePixelRatio || 1); clearSprites(); relabel(); W = innerWidth; H = innerHeight; for (const c of [glc, ovc]) { c.width = Math.round(W * DPR); c.height = Math.round(H * DPR); } setCam(); }
addEventListener('resize', resize);

function render() {
  if (!gl || !GB) return; const pal = dark ? PF_D : PF_L, sky = dark ? SKY_D : SKY_L, fog = [C.d * 1.6 + 900, C.d * 2.6 + 2600];
  gl.viewport(0, 0, glc.width, glc.height); gl.clearColor(...sky, 1); gl.clearStencil(0); gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT | gl.STENCIL_BUFFER_BIT);
  const use = P => { gl.useProgram(P.p); gl.uniformMatrix4fv(P.u.uVP, false, V.m); gl.uniform3fv(P.u.uPal, pal); gl.uniform3fv(P.u.uSky, sky); gl.uniform2fv(P.u.uFog, fog); gl.uniform3fv(P.u.uEye, V.e); };
  const draw = b => { if (b && b.n) { gl.bindVertexArray(b.va); gl.drawElements(gl.TRIANGLES, b.n, gl.UNSIGNED_INT, 0); } };
  const flat = (b, mode, a) => { use(P1); gl.uniform1f(P1.u.uPx, 2 * TAN / H); gl.uniform1i(P1.u.uMode, mode); gl.uniform1f(P1.u.uA, a); draw(b); };
  gl.disable(gl.DEPTH_TEST); gl.disable(gl.CULL_FACE); gl.disable(gl.STENCIL_TEST); gl.enable(gl.BLEND); flat(GB, 0, 1); flat(DB2, 1, 1);
  const m = V.m, vis = CH.filter(c => { const [a, b, z, x, y] = c.a; const o = [0, 0, 0, 0, 0]; for (let i = 0; i < 8; i++) { const X = i & 1 ? x : a, Y = i & 2 ? y : b, Z = i & 4 ? z : 0, w = m[3] * X + m[7] * Y + m[11] * Z + m[15], px = m[0] * X + m[4] * Y + m[8] * Z + m[12], py = m[1] * X + m[5] * Y + m[9] * Z + m[13]; if (px < -w) o[0]++; if (px > w) o[1]++; if (py < -w) o[2]++; if (py > w) o[3]++; if (w < 0) o[4]++; } return !o.includes(8) && Math.hypot(Math.max(a - V.e[0], 0, V.e[0] - x), Math.max(b - V.e[1], 0, V.e[1] - y)) < fog[1]; });
  use(P2); gl.uniform3fv(P2.u.uSun, SUN); gl.uniform1f(P2.u.uDark, dark ? 1 : 0);
  if (S.set.shadow && C.d < 1900) { gl.uniform1i(P2.u.uMode, 1); gl.enable(gl.STENCIL_TEST); gl.stencilFunc(gl.EQUAL, 0, 255); gl.stencilOp(gl.KEEP, gl.KEEP, gl.INCR); for (const c of vis) draw(c.g); gl.disable(gl.STENCIL_TEST); }
  gl.disable(gl.BLEND); gl.enable(gl.DEPTH_TEST); gl.enable(gl.CULL_FACE); gl.uniform1i(P2.u.uMode, 0); for (const c of vis) draw(c.g);
  if (HI) { gl.uniform1i(P2.u.uMode, 2); gl.uniform4fv(P2.u.uHi, dark ? [.95, .5, .5, 1] : [.78, .22, .3, 1]); draw(HI); }
  gl.disable(gl.DEPTH_TEST); gl.disable(gl.CULL_FACE); gl.enable(gl.BLEND); flat(DB2, 1, C.p < .5 ? .75 : .3); flat(DR, 1, 1); gl.bindVertexArray(null);
}

/* ───────── 8. Подписи и метки поверх карты ───────── */
const IC = {
  org: 'M4 21V5l9-2v18M13 9h7v12M3 21h18M7 8h2M7 12h2M7 16h2M16.500 13h.5M16.500 17h.5', camera: 'M4 8.500l12-4 2.200 6.500-12 4zM18 7.500l3 1M9 14l-1 4H3M3 15v6', note: 'M5 3h14v12l-5 6H5zM14 21v-6h5M8.500 8h7M8.500 12h4', event: 'M4 5h16v16H4zM4 10h16M8 3v4M16 3v4M9 15.500l2 2 4-4',
  door: 'M6 21V3h12v18M3 21h18M14 12h.5', gate: 'M4 21V5M4 9h17v4H4M9 9v4M14 9v4M2 21h5', parking: 'M9 20V4h5a4.500 4.500 0 010 9H9', zone: 'M5 6l9-2 6 7-4 9-11-2z', route: 'M8 19h7a4 4 0 000-8H9a4 4 0 010-8h7M5 19h.5M19 3h.5',
  star: 'M12 3l2.700 5.800 6.300.8-4.600 4.400 1.200 6.300-5.600-3.100-5.600 3.100 1.200-6.300L3 9.600l6.300-.8z', flag: 'M6 21V4h13l-3 4 3 4H6', key: 'M8 11a4 4 0 100 8 4 4 0 000-8zM11 12l8-8M16 7l3 3', alert: 'M12 4l9 16H3zM12 10v4M12 17v.2', home: 'M4 11l8-7 8 7v9h-5v-6H9v6H4z', car: 'M4 17v-5l2-5h12l2 5v5zM6 17v2M18 17v2M7.500 13.500h.5M16 13.500h.5M4.500 11h15', tree: 'M12 21v-7M12 3l6 11H6z', box: 'M4 8l8-4 8 4v8l-8 4-8-4zM4 8l8 4 8-4M12 12v8', bolt: 'M13 3L5 14h6l-1 7 8-11h-6z', wifi: 'M3 10a13 13 0 0118 0M6.500 13.500a8 8 0 0111 0M12 18v.2',
  search: 'M11 4a7 7 0 100 14 7 7 0 000-14zM16 16l5 5', plus: 'M12 5v14M5 12h14', list: 'M8 6h12M8 12h12M8 18h12M4 6h.2M4 12h.2M4 18h.2', x: 'M6 6l12 12M18 6L6 18', filter: 'M4 5h16l-6 8v6l-4 2v-8z', north: 'M12 3l5 9H7zM7 12l5 9 5-9', me: 'M20 4L4 11l7 2 2 7z', gear: 'M4 7h9M17 7h3M4 17h3M11 17h9M15 4.500v5M9 14.500v5', photo: 'M4 7h4l2-3h4l2 3h4v13H4zM12 10a3.500 3.500 0 100 7 3.500 3.500 0 000-7z', back: 'M15 5l-7 7 7 7', right: 'M9 5l7 7-7 7', phone: 'M6 3h4l2 5-2.500 1.500a11 11 0 005 5L16 12l5 2v4a2 2 0 01-2 2A16 16 0 014 5a2 2 0 012-2z', undo: 'M8 5L4 9l4 4M4 9h10a5 5 0 010 10h-3', trash: 'M5 7h14M9 7V4h6v3M7 7l1 14h8l1-14', street: 'M8 21L10 3M16 21L14 3M12 5v3M12 11v3M12 17v3', pin: 'M12 21s7-6.500 7-11.500a7 7 0 10-14 0C5 14.500 12 21 12 21zM12 7.500a2 2 0 100 4 2 2 0 000-4z'
};
const ic = (n, s) => `<svg class="i" viewBox="0 0 24 24" aria-hidden="true"${s ? ` style="width:${s}px;height:${s}px"` : ''}><path d="${IC[n] || IC.pin}"/></svg>`;
const SP = new Map(), TM = new Map();                               // готовые картинки подписей (не больше 320) и размеры текста
const clearSprites = () => { for (const s of SP.values()) s.width = s.height = 0; SP.clear(); };
function sprite(key, w, h, f) {
  let s = SP.get(key); if (s) { SP.delete(key); SP.set(key, s); return s; }
  if (SP.size >= 320) { const k = SP.keys().next().value, o = SP.get(k); o.width = o.height = 0; SP.delete(k); }     // сразу отдаём память, иначе iPhone закрывает приложение
  s = document.createElement('canvas'); s.width = Math.ceil(w * DPR); s.height = Math.ceil(h * DPR); const c = s.getContext('2d'); c.scale(DPR, DPR); f(c); s.w = w; s.h = h; SP.set(key, s); return s;
}
const FF = '-apple-system,system-ui,"Segoe UI",Roboto,sans-serif';
function measure(t, size, weight, one) {
  const key = size + weight + (one ? '1' : '') + t; let m = TM.get(key); if (m) return m; const font = `${weight} ${size}px ${FF}`, l = []; ctx.font = font;
  if (one) l.push(t); else { let cur = ''; for (const w of t.split(' ')) { if (cur && (cur + ' ' + w).length > 22 && l.length < 1) { l.push(cur); cur = w; } else cur = cur ? cur + ' ' + w : w; } if (cur.length > 34) cur = cur.slice(0, 32) + '…'; l.push(cur); }
  m = { l, font, lh: size * 1.18, w: Math.max(...l.map(x => ctx.measureText(x).width)) + 8 }; m.h = m.lh * l.length + 6; if (TM.size > 9000) TM.clear(); TM.set(key, m); return m;
}
function textSprite(t, size, weight, col, one) {
  const m = measure(t, size, weight, one);
  return sprite(t + '|' + size + weight + col + dark, m.w, m.h, c => { c.font = m.font; c.textAlign = 'center'; c.textBaseline = 'middle'; c.lineJoin = 'round'; c.lineWidth = 3.4; c.strokeStyle = dark ? 'rgba(18,14,20,.92)' : 'rgba(255,251,246,.94)'; c.fillStyle = col; m.l.forEach((l, i) => { const y = 3 + m.lh * (i + .5); c.strokeText(l, m.w / 2, y); c.fillText(l, m.w / 2, y); }); });
}
function pinSprite(o, sel) { const c = colorOf(o), i = typeOf(o).icon, r = sel ? 21 : 16, w = r * 2 + 8; return sprite('pin' + c + i + r, w, w, x => { x.shadowColor = 'rgba(30,10,10,.35)'; x.shadowBlur = 4; x.shadowOffsetY = 1; x.fillStyle = '#fff'; x.beginPath(); x.arc(w / 2, w / 2, r, 0, 7); x.fill(); x.shadowColor = 'transparent'; x.fillStyle = c; x.beginPath(); x.arc(w / 2, w / 2, r - 2, 0, 7); x.fill(); const k = r / 18; x.translate(w / 2 - 12 * k, w / 2 - 12 * k); x.scale(k, k); x.strokeStyle = '#fff'; x.lineWidth = 2.2; x.lineCap = x.lineJoin = 'round'; x.stroke(new Path2D(IC[i] || IC.pin)); }); }
let hits = [], LAB = [], PINS = [], labT = -1e9, labOld = false, shown = new Set();
const relabel = () => { labT = -1e9; dirty = true; };
const LZ = 150;                                                      // места и номера домов разложены по квадратам 150 м
function binNear(x, y, R, k) { const o = [], a = Math.floor((x - R) / LZ), b = Math.floor((x + R) / LZ), c = Math.floor((y - R) / LZ), d = Math.floor((y + R) / LZ); for (let i = a; i <= b; i++) for (let j = c; j <= d; j++) { const l = S.bins.get(i + ':' + j); if (l) for (const e of l[k]) o.push(e); } return o; }
/* Расстановка: дорогая часть, выполняется не чаще 6 раз в секунду. Между расстановками подписи просто едут вместе с картой. */
function layout() {
  LAB = []; PINS = []; if (!S.map) return; const boxes = [], T = [];
  const free = (x, y, w, h) => { const a = x - w / 2, b = y - h / 2, c = x + w / 2, d = y + h / 2; if (c < 0 || a > W || d < 0 || b > H) return false; for (const q of boxes) if (a < q[2] && c > q[0] && b < q[3] && d > q[1]) return false; boxes.push([a, b, c, d]); return true; };
  const far = (x, y) => Math.hypot(x - V.e[0], y - V.e[1], V.e[2]);
  const mine = visible().filter(o => !UI.draft || UI.draft.id !== o.id); if (UI.draft && UI.draft.xy) mine.push(UI.draft);
  const A = []; for (const o of mine) { const p = project(o.xy[0], o.xy[1], o.z || 0); if (p && p[2] < 9000 && p[0] > -60 && p[0] < W + 60 && p[1] > -60 && p[1] < H + 90) A.push([o, p, o === UI.draft || UI.sel === o.id]); }
  A.sort((a, b) => b[2] - a[2] || a[1][2] - b[1][2]);
  for (const [o, p, sel] of A) { const y = p[1] - (sel ? 38 : 30); if (sel) boxes.push([p[0] - 22, y - 22, p[0] + 22, y + 22]); const pin = sel || free(p[0], y, 30, 30), it = { o, sel, pin, t: null }; PINS.push(it); if (pin) T.push([it, p, y]); }
  for (const [it, p, y] of T) { const { o, sel } = it; if (o.title && (sel || C.d < 1400)) { const c = dark ? '#fff' : '#261b18', m = measure(o.title, 13, 700); if (sel || free(p[0], y - 20 - m.h / 2, m.w, m.h)) it.t = [o.title, 13, 700, c]; } }
  if (!S.set.labels) return;
  const ink = dark ? '#efe2dc' : '#3a2a26', L = [[6500, 13], [3600, 13], [1700, 12], [1700, 12], [600, 12]], on = q => q && q[0] > 0 && q[0] < W && q[1] > 0 && q[1] < H;
  const add = (t, size, weight, col, x, y, z, oy, more) => { const q = project(x, y, z); if (!on(q)) return false; const m = measure(t, size, weight); if (!free(q[0], q[1] + (oy === 'dot' ? m.h / 2 + 3 : oy), m.w, m.h + (oy === 'dot' ? 8 : 0))) return false; LAB.push({ t, size, weight, col, x, y, z, oy, ...more }); return true; };
  for (const p of S.big) { const d = far(p.x, p.y); if (d > (p.c === 'm' ? 3500 : 1500 + Math.sqrt(p.s) * 12)) continue; add(p.n, 13, 600, p.c === 'm' ? (dark ? '#ff9a9e' : '#a3243b') : p.c === 'w' ? (dark ? '#8fc9ec' : '#25678c') : (dark ? '#a9d3a2' : '#3c6b35'), p.x, p.y, 0, 0, { p }); }
  let n = 0; for (const b of S.map.lm) { const d = far(b.c[0], b.c[1]); if (d > (b.sp ? 2300 : 1100)) continue; if (add(b.n, 13, 700, ink, b.c[0], b.c[1], heightOf(b), -6) && ++n > 24) break; }
  n = 0; for (const g of S.streetsByRank) { if (n > 45) break; const [lim, size] = L[g.c]; for (const l of g.l) {
    const d = far(l[0], l[1]); if (d > lim) continue; const a = project(l[0], l[1], 0); if (!on(a)) continue; const k = d * .02, b = project(l[0] + l[2] * k, l[1] + l[3] * k, 0); if (!b) continue; const an = Math.atan2(b[1] - a[1], b[0] - a[0]), cs = Math.abs(Math.cos(an)), sn = Math.abs(Math.sin(an)), m = measure(g.n, size, 600, true);
    if (!free(a[0], a[1], m.w * cs + m.h * sn, m.w * sn + m.h * cs)) continue; LAB.push({ st: l, k, t: g.n, size, x: l[0], y: l[1] }); if (++n > 45) break; } }
  const near = (k, R, max, lim, f) => { const l = []; for (const e of binNear(C.x, C.y, R, k)) { const x = k ? e.c[0] : e.x, y = k ? e.c[1] : e.y, d = far(x, y); if (d < lim) l.push([e, d + (shown.has(e) ? -200 : 0)]); } l.sort((a, b) => a[1] - b[1]); let c = 0, tries = 0; for (const q of l) { if (c >= max || tries++ > 500) break; if (f(q[0])) { c++; next.add(q[0]); } } }, next = new Set();
  if (S.set.poi && C.d < 800) near(0, Math.min(500, C.d * 1.1), 36, 700, p => !p.own && !p.dup && add(p.n, 12, 500, dark ? '#d8c3e6' : '#5a3d78', p.x, p.y, p.z || 0, 'dot', { p, dot: 1 }));
  if (C.d < 600) near(1, Math.min(420, C.d), 40, 560, b => add(b.u, 11, 600, dark ? '#cdb5ab' : '#7a4a3c', b.c[0], b.c[1], heightOf(b), 0));
  shown = next;
}
function overlay(now) {
  if (now - labT > 170) { layout(); labT = now; labOld = false; } else labOld = true;
  ctx.setTransform(DPR, 0, 0, DPR, 0, 0); ctx.clearRect(0, 0, W, H); hits = []; if (!S.map) return;
  const put = (s, x, y) => ctx.drawImage(s, x - s.w / 2, y - s.h / 2, s.w, s.h), out = (q, m) => !q || q[0] < -m || q[0] > W + m || q[1] < -m || q[1] > H + m;
  for (const l of LAB) {
    const q = project(l.x, l.y, l.z || 0); if (out(q, 80)) continue;
    if (l.st) { const b = project(l.x + l.st[2] * l.k, l.y + l.st[3] * l.k, 0); if (!b) continue; let an = Math.atan2(b[1] - q[1], b[0] - q[0]); if (an > Math.PI / 2) an -= Math.PI; if (an < -Math.PI / 2) an += Math.PI; ctx.save(); ctx.translate(q[0], q[1]); ctx.rotate(an); put(textSprite(l.t, l.size, 600, dark ? '#d9c8c0' : '#5b4640', true), 0, 0); ctx.restore(); continue; }
    const s = textSprite(l.t, l.size, l.weight, l.col); if (l.dot) { ctx.fillStyle = l.col; ctx.beginPath(); ctx.arc(q[0], q[1], 3.5, 0, 7); ctx.fill(); put(s, q[0], q[1] + s.h / 2 + 4); } else put(s, q[0], q[1] + l.oy);
    if (l.p) hits.push({ x: q[0], y: q[1] + (l.dot ? 8 : 0), r: l.dot ? 14 : 20, p: l.p });
  }
  for (let i = PINS.length - 1; i >= 0; i--) {
    const { o, sel, pin, t } = PINS[i], p = project(o.xy[0], o.xy[1], o.z || 0); if (out(p, 90)) continue; const c = colorOf(o);
    if (!pin) { ctx.fillStyle = '#fff'; ctx.beginPath(); ctx.arc(p[0], p[1], 7, 0, 7); ctx.fill(); ctx.fillStyle = c; ctx.beginPath(); ctx.arc(p[0], p[1], 5, 0, 7); ctx.fill(); hits.push({ x: p[0], y: p[1], r: 16, o }); continue; }
    const y = p[1] - (sel ? 38 : 30); ctx.strokeStyle = c; ctx.lineWidth = 2.5; ctx.beginPath(); ctx.moveTo(p[0], y); ctx.lineTo(p[0], p[1]); ctx.stroke(); ctx.fillStyle = c; ctx.beginPath(); ctx.arc(p[0], p[1], 3, 0, 7); ctx.fill(); put(pinSprite(o, sel), p[0], y); hits.push({ x: p[0], y, r: 24, o });
    if (t) { const s = textSprite(...t); put(s, p[0], y - (sel ? 25 : 19) - s.h / 2); }
  }
  if (UI.me) { const p = project(UI.me[0], UI.me[1], 0); if (p) { const r = clamp(UI.me[2] / (p[2] * 2 * TAN / H), 0, 300); ctx.fillStyle = 'rgba(38,112,232,.16)'; ctx.beginPath(); ctx.ellipse(p[0], p[1], r, r * Math.max(.2, Math.cos(C.p)), 0, 0, 7); ctx.fill(); ctx.fillStyle = '#fff'; ctx.beginPath(); ctx.arc(p[0], p[1], 10, 0, 7); ctx.fill(); ctx.fillStyle = '#2670e8'; ctx.beginPath(); ctx.arc(p[0], p[1], 7, 0, 7); ctx.fill(); } }
  const t3 = $('#side button'); if (t3) { const l = C.p < .3 ? '3D' : '2D'; if (t3.textContent !== l) t3.textContent = l; }
  const n = $('#north svg'); if (n) n.style.transform = `rotate(${-C.b}rad)`;
}
let prevT = 0, slow = 0, cnt = 0;
function loop(t) {
  requestAnimationFrame(loop); if (document.hidden) { prevT = 0; return; } if (anim) anim(t);
  else if (vel && !pts.size) { const k = 16; C.x += vel[0] * k; C.y += vel[1] * k; vel[0] *= .93; vel[1] *= .93; if (Math.hypot(vel[0], vel[1]) * 1000 < C.d * .02) vel = null; setCam(); }
  if (dirty && gl) {
    if (prevT) { const dt = t - prevT; if (dt < 250) { slow += dt; if (++cnt >= 24) { if (slow / cnt > 27 && QUAL > 1.25) { QUAL = QUAL > 1.5 ? 1.5 : 1.25; resize(); } slow = cnt = 0; } } }   // телефон не успевает: слегка снижаем чёткость
    prevT = t; dirty = false; render(); overlay(t);
  } else { prevT = 0; if (labOld && gl && t - labT > 170) overlay(t); }
}

/* ───────── 9. Мои объекты ───────── */

const BASE = [
  { id: 'org', name: 'Организация', many: 'Организации', icon: 'org', color: '#a3243b', geom: 'point', f: ['cat', 'phone', 'email', 'site', 'hours', 'floor', 'contacts'] },
  { id: 'camera', name: 'Камера', many: 'Камеры', icon: 'camera', color: '#1d5fbf', geom: 'point', f: ['cam', 'link', 'contacts'] },
  { id: 'note', name: 'Заметка', many: 'Заметки', icon: 'note', color: '#b86a00', geom: 'point', f: ['date'] },
  { id: 'event', name: 'Событие', many: 'События', icon: 'event', color: '#7a3fb0', geom: 'point', f: ['date', 'time'] },
  { id: 'door', name: 'Вход', many: 'Входы', icon: 'door', color: '#19794f', geom: 'point', f: ['access'] },
  { id: 'gate', name: 'Въезд', many: 'Въезды', icon: 'gate', color: '#0b7685', geom: 'point', f: ['access'] },
  { id: 'parking', name: 'Парковка', many: 'Парковки', icon: 'parking', color: '#3a49c4', geom: 'point', f: ['access', 'places'] },
  { id: 'zone', name: 'Зона', many: 'Зоны', icon: 'zone', color: '#d14b1f', geom: 'poly', f: ['color'] },
  { id: 'route', name: 'Маршрут', many: 'Маршруты', icon: 'route', color: '#c2187a', geom: 'line', f: ['color'] }];
const COLORS = ['#a3243b', '#d14b1f', '#b86a00', '#5d7a12', '#19794f', '#0b7685', '#1d5fbf', '#3a49c4', '#7a3fb0', '#c2187a', '#5c5350'];
const ICONS = ['star', 'flag', 'key', 'alert', 'home', 'car', 'tree', 'box', 'bolt', 'wifi', 'org', 'pin'];
const allTypes = () => [...BASE, ...S.types];
const typeOf = o => allTypes().find(t => t.id === o.type) || { id: o.type, name: 'Объект', many: 'Объекты', icon: 'pin', color: '#5c5350', geom: o.g ? 'line' : 'point', f: [] };
const colorOf = o => o.color || typeOf(o).color;
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const uid = () => Date.now().toString(36) + Math.random().toString(36).slice(2, 8);
function place(o) {                                                  // экранные координаты объекта из широты и долготы
  if (o.g) { o.pts = o.g.flatMap(p => toXY(p[0], p[1])); if (typeOf(o).geom === 'poly' && o.pts.length >= 6) { const c = center(o.pts); o.xy = inRing(o.pts, ...c) ? c : [o.pts[0], o.pts[1]]; } else { const k = Math.floor(o.pts.length / 4) * 2; o.xy = [o.pts[k], o.pts[k + 1]]; } o.z = 0; }
  else { o.xy = toXY(o.p[0], o.p[1]); const b = S.map && findAt(S.map.b, GRID, ...o.xy); o.z = o.type === 'camera' ? (o.height || 4) : b ? heightOf(b) : 0; }
  return o;
}
const plain = o => { const { xy, pts, z, addP, delP, ...r } = o; return r; };
const pass = o => (!S.only.size || S.only.has(o.type)) && (!S.tags.size || (o.tags || []).some(t => S.tags.has(t))) && (!S.photo || o.ph > 0) && (!S.contact || (o.contacts || []).length > 0);
const filtering = () => S.only.size || S.tags.size || S.photo || S.contact;
const visible = () => S.set.mine ? S.objs.filter(pass) : [];
const byId = id => S.objs.find(o => o.id === id), orgOf = o => o.org ? byId(o.org) : null, camsOf = o => S.objs.filter(c => c.type === 'camera' && c.org === o.id);
const callList = o => { const g = orgOf(o), l = (o.contacts || []).map(c => ({ ...c })); if (g) { const cs = (g.contacts || []).filter(c => !o.con || c.id === o.con); l.push(...cs.map(c => ({ ...c, org: g.title }))); if (g.phone && !(o.con && cs.length)) l.push({ n: g.title, r: 'Телефон организации', p: g.phone }); } return l; };
const hay = o => { const g = o.type === 'camera' && orgOf(o); return [o.title, typeOf(o).name, o.desc, o.addr, o.cat, o.phone, o.email, o.site, o.owner, g && g.title, ...(o.tags || []), ...[...(o.contacts || []), ...(g && g.contacts || [])].flatMap(c => [c.n, c.r, c.p])].filter(Boolean).join(' ').toLowerCase(); };
/* Часы работы: из записи OSM (Mo-Fr 09:00-18:00) в русскую и обратно, плюс «открыто сейчас» */
const DN = ['Mo', 'Tu', 'We', 'Th', 'Fr', 'Sa', 'Su'], DR_ = ['Пн', 'Вт', 'Ср', 'Чт', 'Пт', 'Сб', 'Вс'];
function parseHours(v) {
  let q = String(v || '').trim(); if (!q) return null; DR_.forEach((d, i) => { q = q.replace(new RegExp(d, 'gi'), DN[i]); }); q = q.replace(/[–—]/g, '-').replace(/круглосуточно/gi, '24/7').replace(/ежедневно/gi, 'Mo-Su').replace(/выходной|closed/gi, 'off').replace(/\s*-\s*/g, '-').replace(/\s*,\s*/g, ',');
  if (q === '24/7') return DN.map(() => [[0, 1440]]); const w = DN.map(() => []);
  for (const part of q.split(';').map(x => x.trim()).filter(Boolean)) {
    if (/^PH\b/.test(part)) continue; const m = part.match(/^((?:(?:Mo|Tu|We|Th|Fr|Sa|Su)(?:-(?:Mo|Tu|We|Th|Fr|Sa|Su))?,?)+)?\s*(off|24\/7|(?:\d{1,2}:\d\d-\d{1,2}:\d\d,?)+)$/); if (!m) return null;
    const ds = []; if (!m[1]) ds.push(0, 1, 2, 3, 4, 5, 6); else for (const g of m[1].split(',').filter(Boolean)) { const [a, b] = g.split('-').map(x => DN.indexOf(x)); if (b === undefined) ds.push(a); else for (let i = a; ; i = (i + 1) % 7) { ds.push(i); if (i === b) break; } }
    const ts = m[2] === 'off' ? [] : m[2] === '24/7' ? [[0, 1440]] : m[2].split(',').filter(Boolean).map(x => { const [a, b, c, d] = x.split(/[:-]/).map(Number); if (a > 24 || c > 26 || b > 59 || d > 59) return null; let e = c * 60 + d; const z = a * 60 + b; if (e <= z) e += 1440; return [z, e]; }); if (ts.includes(null)) return null; for (const d of ds) w[d] = ts;
  }
  return w;
}
const hhmm = m => { m = m > 1440 ? m - 1440 : m; return String(Math.floor(m / 60)).padStart(2, '0') + ':' + String(m % 60).padStart(2, '0'); };
function hoursText(v) {
  const w = parseHours(v); if (!w) return v || ''; const k = w.map(t => t.map(([a, b]) => a === 0 && b === 1440 ? 'круглосуточно' : hhmm(a) + '–' + hhmm(b)).join(', ') || 'выходной'), o = [];
  for (let i = 0; i < 7; ) { let j = i; while (j < 6 && k[j + 1] === k[i]) j++; o.push((i === 0 && j === 6 ? 'Ежедневно' : i === j ? DR_[i] : DR_[i] + '–' + DR_[j]) + ' ' + k[i]); i = j + 1; } return o.join('; ').replace('Ежедневно круглосуточно', 'Круглосуточно');
}
function openNow(v) {                                                // время Еревана: UTC+4, без перехода на летнее
  const w = parseHours(v); if (!w) return null; const n = new Date(Date.now() + 4 * 36e5), d = (n.getUTCDay() + 6) % 7, m = n.getUTCHours() * 60 + n.getUTCMinutes();
  for (const [a, b] of w[d]) if (m >= a && m < b) return { on: true, all: a === 0 && b === 1440, t: hhmm(b) }; for (const [, b] of w[(d + 6) % 7]) if (b > 1440 && m < b - 1440) return { on: true, t: hhmm(b) }; const nx = w[d].find(([a]) => a > m); return { on: false, t: nx ? hhmm(nx[0]) : '' };
}
const openLabel = v => { const o = openNow(v); return !o ? '' : o.on ? (o.all ? 'Открыто круглосуточно' : 'Открыто до ' + o.t) : o.t ? 'Закрыто, откроется в ' + o.t : 'Сейчас закрыто'; };
const words = q => q.toLowerCase().split(/\s+/).filter(Boolean);
const lenOf = p => { let s = 0; for (let i = 2; i < p.length; i += 2) s += Math.hypot(p[i] - p[i - 2], p[i + 1] - p[i - 1]); return s; };
const meters = v => v < 1000 ? Math.round(v) + ' м' : (v / 1000).toFixed(2).replace('.', ',') + ' км';
const day = s => { const [y, m, d] = s.split('-'); return `${d}.${m}.${y}`; };
function nearAddr(x, y) { let best = '', bd = 45; const i = Math.floor(x / CELL), j = Math.floor(y / CELL); for (let a = -1; a < 2; a++) for (let b = -1; b < 2; b++) for (const k of GRID.get((i + a) + ':' + (j + b)) || []) { const B = S.map.b[k]; if (!B.a) continue; const d = inPoly(B.r, x, y) ? 0 : Math.min(...B.r[0].map((v, n, r) => n % 2 ? 1e9 : segDist(x, y, v, r[n + 1], r[(n + 2) % r.length], r[(n + 3) % r.length]))); if (d < bd) { bd = d; best = B.a; } } return best; }
async function shrink(file) {
  const url = URL.createObjectURL(file);
  try { const im = new Image(); im.src = url; await im.decode(); const k = Math.min(1, 1600 / Math.max(im.naturalWidth, im.naturalHeight)), c = document.createElement('canvas'); c.width = Math.round(im.naturalWidth * k); c.height = Math.round(im.naturalHeight * k); c.getContext('2d').drawImage(im, 0, 0, c.width, c.height); const b = await new Promise(r => c.toBlob(r, 'image/jpeg', .82)); return await b.arrayBuffer(); }
  finally { URL.revokeObjectURL(url); }
}
const photosOf = id => DB.run('photos', 'readonly', s => s.index('obj').getAll(id));
const urls = new Set(); const purl = b => { const u = URL.createObjectURL(new Blob([b], { type: 'image/jpeg' })); urls.add(u); return u; };
const freeUrls = () => { for (const u of urls) URL.revokeObjectURL(u); urls.clear(); };

/* ───────── 10. Интерфейс ───────── */
const UI = { sel: null, draft: null, draw: null, me: null, q: '', build: null };
const sheet = $('#sheet'), body = $('#body'), foot = $('#foot');
let act = {};                                                        // обработчики кнопок текущего окна: data-a="имя"
const run = e => { const b = e.target.closest('[data-a]'); if (b) { const f = act[b.dataset.a] || ACT[b.dataset.a]; if (f) f(b.dataset.v, b); } };
document.addEventListener('click', run);
document.addEventListener('visibilitychange', () => { if (!document.hidden && S.map) chrome(); });   // новый день: пересчитать срочные
function open(title, html, buttons, handlers, cls = '') { act = handlers || {}; UI.onInput = null; $('#sheet h2').textContent = title; body.innerHTML = html; foot.innerHTML = buttons || ''; body.scrollTop = 0; sheet.className = 'on ' + cls; $('#bar').hidden = true; }
function close(keep) { sheet.className = sheet.className.replace(/\bon\b/, ''); $('#bar').hidden = false; act = {}; UI.onInput = null; UI.build = null; if (!keep) { UI.sel = null; UI.draft = null; UI.rq = false; highlight(null); freeUrls(); buildShapes(); } document.activeElement && document.activeElement.blur(); scrollTo(0, 0); }
body.addEventListener('input', e => UI.onInput && UI.onInput(e)); body.addEventListener('change', e => UI.onInput && UI.onInput(e));
{ const h = $('#sheet header'); let y0 = null; h.addEventListener('pointerdown', e => { if (!e.target.closest('button')) { y0 = e.clientY; h.setPointerCapture(e.pointerId); sheet.style.transition = 'none'; } }); h.addEventListener('pointermove', e => { if (y0 != null) sheet.style.transform = `translateY(${Math.max(0, e.clientY - y0)}px)`; }); const end = e => { if (y0 == null) return; const d = e.clientY - y0; y0 = null; sheet.style.transition = sheet.style.transform = ''; if (d > 90) ACT.close(); }; h.addEventListener('pointerup', end); h.addEventListener('pointercancel', end); }
let tt; const toast = s => { const t = $('#toast'); t.textContent = s; t.className = 'on'; clearTimeout(tt); tt = setTimeout(() => t.className = '', 2800); };
const ask = (title, text, ok, no = 'Отмена') => new Promise(r => { const d = $('#dlg'); d.innerHTML = `<div role="alertdialog"><h2>${esc(title)}</h2><p class="m">${esc(text)}</p><div class="row"><button class="btn w" data-r="0">${esc(no)}</button><button class="btn p w" data-r="1">${esc(ok)}</button></div></div>`; d.hidden = false; d.onclick = e => { const b = e.target.closest('[data-r]'); if (b) { d.hidden = true; r(b.dataset.r === '1'); } }; });
const dotIcon = t => `<span class="ico" style="background:${t.color}">${ic(t.icon, 22)}</span>`;

function chrome() {
  const n = visible().length;
  $('#find').innerHTML = ic('search', 22) + '<span>Улица, дом, мой объект</span>'; $('#find').dataset.a = 'list'; $('#find').dataset.v = 'focus';
  $('#unf').hidden = !filtering(); $('#unf').textContent = `${n} из ${S.objs.length} ×`; $('#unf').dataset.a = 'clear'; $('#unf').setAttribute('aria-label', 'Сбросить фильтр'); { const u = urgent().length; $('#urg').hidden = !u; $('#urg').textContent = 'Срочно: ' + u; $('#urg').dataset.a = 'urgent'; }
  $('#side').innerHTML = `<button data-a="tilt" aria-label="Наклон карты">${C.p < .3 ? '3D' : '2D'}</button><button id="north" data-a="north" aria-label="Север вверх">${ic('north')}</button><button data-a="me" class="${UI.watch ? 'on' : ''}" aria-label="Где я">${ic('me')}</button>`;
  $('#bar').innerHTML = `<button data-a="list">${ic('list')}Объекты</button><button class="main" data-a="add">${ic('plus')}Добавить</button><button data-a="more" aria-label="Настройки">${ic('gear')}</button>`;
  $('#sheet .x').innerHTML = ic('x', 20); $('#sheet .x').dataset.a = 'close'; relabel();
}
function refresh() { buildShapes(); chrome(); }

const ACT = {
  async close() { if ((UI.draft || UI.rq) && UI.dirtyForm && !await ask('Закрыть без сохранения?', 'Введённые данные пропадут.', 'Закрыть', 'Остаться')) return; UI.dirtyForm = false; close(); },
  clear() { S.only.clear(); S.tags.clear(); S.photo = S.contact = false; refresh(); if (sheet.classList.contains('on') && UI.list) showList(); },
  tilt() { const f = C.p < .3; fly({ p: f ? .95 : 0 }, 500); },
  north() { fly({ b: 0 }, 450); },
  me() {
    if (UI.watch) { navigator.geolocation.clearWatch(UI.watch); UI.watch = 0; UI.me = null; return chrome(); }
    if (!navigator.geolocation) return toast('Геолокация недоступна'); let first = true;
    UI.watch = navigator.geolocation.watchPosition(p => { const [x, y] = toXY(p.coords.latitude, p.coords.longitude); UI.me = [x, y, p.coords.accuracy]; dirty = true; if (first) { first = false; if (x < X0 || x > X1 || y < Y0 || y > Y1) toast('Вы за пределами карты Кентрона'); else fly({ x, y, d: Math.min(C.d, 700) }); } }, e => { navigator.geolocation.clearWatch(UI.watch); UI.watch = 0; chrome(); toast(e.code === 1 ? 'Разрешите доступ к геопозиции в Настройках iPhone' : 'Не удалось определить место'); }, { enableHighAccuracy: true, maximumAge: 5000 }); chrome();
  },
  list(v) { showList(v === 'focus'); }, add() { pickType(); }, more() { showMore(); },
  obj(id) { const o = S.objs.find(o => o.id === id); if (o) showObj(o, true); },
};

/* Нажатия на карту */
UI.tap = (x, y) => {
  if (UI.draw) { if (UI.draw.geom === 'point') { const h = spot(x, y); if (h) fly({ x: C.x + h.x - (groundAt(W / 2, H / 2) || [C.x])[0], y: C.y + h.y - (groundAt(W / 2, H / 2) || [0, C.y])[1] }, 250); return; } const g = groundAt(x, y); if (g) addPt(g); return; }
  if (UI.draft) return;
  let best = null, bd = 1e9; for (const h of hits) { const d = Math.hypot(h.x - x, h.y - y); if (d < h.r && d < bd) { bd = d; best = h; } }
  if (best) return best.o ? showObj(best.o) : showPoi(best.p);
  const b = pickBuilding(x, y); if (b) return showBuilding(b.b, b);
  const g = groundAt(x, y); if (g) { const px = g[2] * 2 * TAN / H * 14; for (const o of visible()) { if (!o.pts) continue; if (typeOf(o).geom === 'poly' ? inRing(o.pts, g[0], g[1]) : o.pts.some((v, i) => i % 2 === 0 && i + 3 < o.pts.length && segDist(g[0], g[1], v, o.pts[i + 1], o.pts[i + 2], o.pts[i + 3]) < px)) return showObj(o); } }
  if (sheet.classList.contains('on')) close();
};
UI.long = (x, y) => { if (UI.draw || UI.draft) return; const h = spot(x, y); if (h) pickType(h); };
function spot(x, y) { const b = pickBuilding(x, y); if (b) return b; const g = groundAt(x, y); return g && { x: g[0], y: g[1], z: 0 }; }

/* Список, поиск, фильтры */
function showList(focus) {
  UI.list = true; const tags = [...new Set(S.objs.flatMap(o => o.tags || []))].sort((a, b) => a.localeCompare(b, 'ru'));
  const chip = (a, v, on, h) => `<button class="chip${on ? ' on' : ''}" data-a="${a}" data-v="${esc(v)}" aria-pressed="${!!on}">${h}</button>`;
  const cnt = {}; for (const o of S.objs) cnt[o.type] = (cnt[o.type] || 0) + 1;
  open('Объекты', segList('l') + `<input id="q" type="search" enterkeyhint="search" autocomplete="off" placeholder="Название, адрес, телефон, контакт" aria-label="Поиск" value="${esc(UI.q)}"><div style="height:10px"></div>
    <div class="chips">${chip('all', '', !filtering(), 'Все')}${allTypes().filter(t => cnt[t.id]).map(t => chip('type', t.id, S.only.has(t.id), `<i class="dot" style="background:${t.color}"></i>${esc(t.many || t.name)} ${cnt[t.id]}`)).join('')}${S.objs.some(o => o.ph) ? chip('photo', '', S.photo, 'С фото') : ''}${S.objs.some(o => (o.contacts || []).length) ? chip('contact', '', S.contact, 'С контактами') : ''}</div>
    ${tags.length ? `<div class="chips">${tags.map(t => chip('tag', t, S.tags.has(t), '#' + esc(t))).join('')}</div>` : ''}<div id="res"></div>`, '', {
    all: () => ACT.clear(), type: v => { S.only.has(v) ? S.only.delete(v) : S.only.add(v); refresh(); showList(); }, tag: v => { S.tags.has(v) ? S.tags.delete(v) : S.tags.add(v); refresh(); showList(); }, photo: () => { S.photo = !S.photo; refresh(); showList(); }, contact: () => { S.contact = !S.contact; refresh(); showList(); },
    b: i => { const b = S.map.b[+i]; close(); showBuilding(b, { x: b.c[0], y: b.c[1], z: heightOf(b) }, true); }, st: i => { const l = S.map.streets[+i].l, k = l[Math.floor(l.length / 2)]; close(); fly({ x: k[0], y: k[1], d: 900 }); }, p: i => { close(); showPoi(S.map.p[+i], true); }, add: () => pickType()
  }, 'tall');
  results(); UI.onInput = e => { if (e.target.id === 'q') { UI.q = e.target.value; results(); } }; if (focus) $('#q').focus();
}
function results() {
  const w = words(UI.q), ok = s => w.every(x => s.includes(x)); let h = '';
  const mine = S.objs.filter(o => pass(o) && ok(hay(o))).sort((a, b) => b.t - a.t);
  const li = (a, v, i, t, s) => `<button class="li" data-a="${a}" data-v="${esc(v)}">${i}<span><b>${esc(t)}</b><span class="m s">${esc(s)}</span></span></button>`, gi = n => `<span class="ico" style="background:var(--card);color:var(--ink)">${ic(n, 22)}</span>`;
  if (mine.length) h += (w.length ? '<h3>Мои объекты</h3>' : '') + mine.slice(0, 200).map(o => li('obj', o.id, dotIcon({ color: colorOf(o), icon: typeOf(o).icon }), o.title || typeOf(o).name, [typeOf(o).name, orgOf(o) && orgOf(o).title, o.date && day(o.date), o.addr].filter(Boolean).join(' · '))).join('') + (mine.length > 200 ? `<p class="m s">Показаны первые 200 из ${mine.length}. Уточните поиск.</p>` : '');
  if (w.length && UI.q.trim().length > 1) {
    const Q = UI.q.trim().toLowerCase(), sc = n => { const l = n.toLowerCase(); return l === Q ? 0 : l.startsWith(Q) ? 1 + l.length / 1e3 : 2 + l.length / 1e3; }, rank = (l, f, n) => l.map(e => [e, sc(f(e[0]))]).sort((a, b) => a[1] - b[1]).slice(0, n).map(e => e[0]);
    let st = S.map.streets.map((s, i) => [s, i]).filter(([s]) => ok(s.q)), bs = [], ps = [];
    S.map.b.forEach((b, i) => { if (!b.of && (b.n || b.a) && ok(b.q + ' ' + b.a.toLowerCase())) bs.push([b, i]); }); S.map.p.forEach((p, i) => { if (!p.own && ok(p.q + ' ' + (p.a || '').toLowerCase())) ps.push([p, i]); });
    st = rank(st, s => s.n, 6); bs = rank(bs, b => b.a && ok(b.a.toLowerCase()) ? b.a : b.n || b.a, 25); ps = rank(ps, p => p.n, 25);
    if (st.length + bs.length + ps.length) h += '<h3>На карте</h3>' + st.map(([s, i]) => li('st', i, gi('street'), s.n, 'Улица')).join('') + bs.map(([b, i]) => li('b', i, gi('org'), b.n || b.a, b.n ? b.a || 'Здание' : 'Здание')).join('') + ps.map(([p, i]) => li('p', i, gi('pin'), p.n, [p.k || POI[p.c], p.a].filter(Boolean).join(' · '))).join('');
  }
  if (!h) h = w.length || filtering() ? '<p class="m">Ничего не нашлось. Проверьте написание или сбросьте фильтр.</p>' : `<p class="m">Здесь появятся ваши организации, камеры и заметки. Нажмите «Добавить» или удерживайте палец на нужном месте карты.</p><button class="btn p" data-a="add">${ic('plus')}Добавить объект</button>`;
  $('#res').innerHTML = h;
}
const POI = { m: 'Станция', a: 'Место', s: 'Магазин', t: 'Достопримечательность', o: 'Организация', g: 'Парк или площадь', w: 'Водоём' };

/* Карточки */
const telLinks = v => splitTel(v).map(p => `<a href="tel:${esc(p.replace(/[^\d+*#]/g, ''))}">${esc(p)}</a>`).join('<br>') || esc(v);
const siteLink = v => `<a href="${esc(/^https?:\/\//i.test(v) ? v : 'https://' + v)}" target="_blank" rel="noopener">${esc(String(v).replace(/^https?:\/\/(www\.)?/i, '').replace(/\/$/, ''))}</a>`;
const hoursHtml = v => { const l = openLabel(v), n = openNow(v); return (l ? `<b class="${n.on ? 'ok' : 'm'}">${l}</b><br>` : '') + esc(hoursText(v)); };
const callRow = c => { const p = splitTel(c.p)[0] || c.p; return `<div class="li call"><span><b>${esc(c.n || c.r)}</b><span class="m s">${esc([c.n && c.r, c.org].filter(Boolean).join(' · '))}</span></span>${p ? `<a class="btn p" href="tel:${esc(p.replace(/[^\d+*#]/g, ''))}" aria-label="Позвонить: ${esc(c.n || c.r)}">${ic('phone', 20)}${esc(p)}</a>` : '<span class="m s">нет номера</span>'}</div>`; };
const findLink = (n, a) => `<a class="btn w" style="margin:6px 0 10px;width:100%" target="_blank" rel="noopener" href="https://www.google.com/search?q=${encodeURIComponent([n, a, 'Ереван телефон часы работы'].filter(Boolean).join(' '))}">${ic('search', 20)}Найти в интернете</a>`;
async function showObj(o, go) {
  UI.list = false; const t = typeOf(o); UI.sel = o.id; highlight(null);
  const rows = []; const r = (k, v) => v && rows.push(`<dt>${k}</dt><dd>${v}</dd>`);
  r('Вид', esc(o.cat)); r('Адрес', esc(o.addr)); r('Этаж', esc(o.floor)); r('Телефон', o.phone && telLinks(o.phone)); r('Часы', o.hours && hoursHtml(o.hours)); r('Сайт', o.site && siteLink(o.site)); r('Почта', o.email && `<a href="mailto:${esc(o.email)}">${esc(o.email)}</a>`); r('Дата', o.date && day(o.date) + (o.time ? ', ' + esc(o.time) : '')); r('Доступ', esc(o.access)); r('Мест', esc(o.places));
  const g = o.type === 'camera' && orgOf(o);
  if (o.type === 'camera') { r('Состояние', esc(o.status)); r('Обзор', `направление ${o.dir || 0}°, угол ${o.fov}°, до ${o.range} м`); if (S.set.vis !== false) { const v = camVis(o), nb = v.by.filter(b => b.a || b.n).map(b => b.n || b.a); r('Видно', `<b>${Math.round(v.share * 100)}%</b> сектора, ${Math.round(v.area).toLocaleString('ru')} м² земли${v.share < .995 && nb.length ? `<br><span class="m s">Закрывают: ${esc([...new Set(nb)].slice(0, 3).join('; '))}</span>` : ''}${v.inside ? '<br><span class="m s">Камера стоит в глубине здания, его стены не учтены. Передвиньте её к фасаду.</span>' : ''}`); }
    r('Высота', o.height && o.height + ' м'); r('Архив', o.keep && days(o.keep)); r('Владелец', esc(o.owner)); r('Организация', g && `<button class="lnk" data-a="obj" data-v="${esc(g.id)}">${esc(g.title || 'Без названия')}</button>`); }
  if (t.geom === 'poly') r('Площадь', Math.round(Math.abs(area(o.pts))).toLocaleString('ru') + ' м²'); if (t.geom === 'line') r('Длина', meters(lenOf(o.pts)));
  r('Метки', (o.tags || []).map(x => '#' + esc(x)).join(' ')); if (o.p) r('Координаты', o.p.map(v => v.toFixed(6)).join(', '));
  let who = ''; if (o.type === 'camera') { const l = callList(o); who = '<h3 style="margin-top:4px">Кому звонить по этой камере</h3>' + (l.length ? l.map(callRow).join('') : '<p class="m s">Пока никого. Свяжите камеру с организацией или добавьте человека.</p>') + `<div class="row" style="margin:10px 0 14px"><button class="btn w" data-a="edit">${g ? 'Сменить организацию' : 'Связать с организацией'}</button><button class="btn w" data-a="con">${ic('plus', 20)}Человек</button></div>`; who += `<h3>Запросы записей</h3>${(o.reqs || []).slice().sort((a, b) => !!DONE[a.s] - !!DONE[b.s] || b.t - a.t).map(q => reqRow({ o, q })).join('')}<button class="btn p" style="width:100%;margin:10px 0 14px" data-a="nreq">Запросить запись</button>`; }
  const cams = o.p && o.type !== 'camera' && o.type !== 'org' ? S.objs.filter(c => c.type === 'camera') : []; if (cams.length) { const l = cams.filter(c => sees(c, ...o.xy)); who = '<h3>Камеры, которые видят это место</h3>' + (l.map(c => `<button class="li" data-a="ask" data-v="${esc(c.id)}">${dotIcon(typeOf(c))}<span><b>${esc(c.title || 'Камера')}</b><span class="m s">Запросить запись</span></span>${ic('right', 20)}</button>`).join('') || '<p class="m s">Ни одна из добавленных камер сюда не смотрит.</p>'); }
  if (o.type === 'org') { const cs = camsOf(o); who = '<h3>Руководитель и контакты</h3>' + (o.contacts || []).map(callRow).join('') + `<button class="btn" style="margin:10px 0 4px" data-a="con">${ic('plus', 20)}${(o.contacts || []).length ? 'Ещё контакт' : 'Добавить руководителя'}</button><h3>Камеры организации</h3>${cs.map(c => `<button class="li" data-a="obj" data-v="${esc(c.id)}">${dotIcon(typeOf(c))}<span><b>${esc(c.title || 'Камера')}</b><span class="m s">${esc([c.status, c.addr].filter(Boolean).join(' · '))}</span></span></button>`).join('')}<button class="btn" style="margin:10px 0 14px" data-a="cam">${ic('plus', 20)}Камера</button>`; }
  open(o.title || t.name, `<p class="m" style="display:flex;align-items:center;gap:8px"><i class="dot" style="background:${colorOf(o)}"></i>${esc(t.name)}</p>${o.type === 'camera' ? who : ''}${o.desc ? `<p class="txt">${esc(o.desc)}</p>` : ''}<dl>${rows.join('')}</dl>${o.type === 'org' ? (o.phone && o.hours ? '' : findLink(o.title, o.addr)) + who : o.type === 'camera' ? '' : who}<div class="ph" id="ph"></div>`,
    `<button class="btn w" data-a="edit">Изменить</button><button class="btn" data-a="move" aria-label="Переместить">${ic('pin')}</button><button class="btn d" data-a="del" aria-label="Удалить">${ic('trash')}</button>`, {
    edit: () => form({ ...o, contacts: (o.contacts || []).map(c => ({ ...c })) }), move: () => { close(true); startDraw(t, o); }, con: () => contactForm(o), nreq: () => reqForm(o), ask: v => reqForm(byId(v), null, { date: o.date || iso(new Date()), a: o.time || '', x: o.title || '' }),
    cam: () => { close(true); create(BASE[1], { x: o.xy[0], y: o.xy[1], z: 4 }, { org: o.id, title: 'Камера: ' + (o.title || 'организация') }); },
    del: async () => {
      const cs = o.type === 'org' ? camsOf(o) : []; if (!await ask('Удалить объект?', `«${o.title || t.name}» и его фото удалятся с телефона.${(o.reqs || []).length ? ` Удалится и журнал запросов по этой камере (${o.reqs.length}).` : ''}${cs.length ? ` Камеры (${cs.length}) останутся, но без связи с организацией.` : ''}`, 'Удалить')) return;
      for (const c of cs) { delete c.org; delete c.con; await DB.run('objs', 'readwrite', s => s.put(plain(c))); } for (const p of await photosOf(o.id)) await DB.run('photos', 'readwrite', s => s.delete(p.id)); await DB.run('objs', 'readwrite', s => s.delete(o.id)); S.objs = S.objs.filter(q => q !== o); linkOsm(); close(); refresh(); toast('Удалено');
    },
    pic: v => viewPhoto(v)
  }, 'half');
  buildShapes(); if (go) { const L = o.pts ? Math.max(...o.pts.map((v, i) => Math.abs(v - o.xy[i % 2]))) : 0; fly({ x: o.xy[0], y: o.xy[1], z: o.z, d: o.pts ? clamp(L * 6, 300, 4000) : clamp(Math.min(C.d, 480), (o.z || 0) * 3.5, 1200) }, 800, .28); }
  if (o.ph) { const ps = await photosOf(o.id); if (UI.sel === o.id && $('#ph')) $('#ph').innerHTML = ps.map(p => { const u = purl(p.b); return `<button data-a="pic" data-v="${u}" aria-label="Открыть фото"><img src="${u}" alt=""></button>`; }).join(''); }
}
/* Журнал запросов записей. Запрос хранится внутри камеры: o.reqs = [{ id, date, a, b, until, s, log:[{ t, s, w, x }] }] */
const RS = { new: 'Нужно позвонить', asked: 'Запрошено', promised: 'Обещали дать', got: 'Запись получена', no: 'Отказ', lost: 'Запись стёрта' }, DONE = { got: 1, no: 1, lost: 1 };
const plural = (n, a, b, c) => { n = Math.abs(n); const d = n % 10, h = n % 100; return d === 1 && h !== 11 ? a : d > 1 && d < 5 && (h < 12 || h > 14) ? b : c; }, days = n => n + ' ' + plural(n, 'день', 'дня', 'дней');
const iso = d => `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, '0')}-${String(d.getDate()).padStart(2, '0')}`, dnum = v => Date.parse(v + 'T00:00:00Z') / 864e5, addDays = (v, n) => new Date((dnum(v) + n) * 864e5).toISOString().slice(0, 10);
const left = q => q.until ? dnum(q.until) - dnum(iso(new Date())) : null, isUrgent = q => !DONE[q.s] && q.until && left(q) <= 3;
const leftText = q => { const n = left(q); if (n == null) return 'Срок хранения не указан'; return n < 0 ? 'Срок хранения истёк ' + days(-n) + ' назад' : n === 0 ? 'Запись могут стереть сегодня' : 'До удаления записи: ' + days(n); };
const allReqs = () => S.objs.flatMap(o => (o.reqs || []).map(q => ({ o, q }))), urgent = () => allReqs().filter(e => isUrgent(e.q));
const whenReq = q => [day(q.date), q.a && q.b ? q.a + '–' + q.b : q.a || q.b].filter(Boolean).join(', ');
const reqRow = ({ o, q }, cam) => `<button class="li" data-a="req" data-v="${esc(o.id + '|' + q.id)}"><span><b>${esc(cam ? o.title || 'Камера' : 'Запись за ' + whenReq(q))}</b><span class="m s">${esc(cam ? 'Запись за ' + whenReq(q) + ' · ' + RS[q.s] : RS[q.s])}</span>${DONE[q.s] ? '' : `<span class="s ${isUrgent(q) ? 'bad' : 'm'}">${esc(leftText(q))}</span>`}</span>${ic('right', 20)}</button>`;
ACT.req = v => { const [a, b] = v.split('|'), o = byId(a), q = o && (o.reqs || []).find(q => q.id === b); if (q) showReq(o, q); };
ACT.journal = () => showJournal(); ACT.urgent = () => showJournal('hot');
function showJournal(f = 'open') {
  UI.list = false; UI.sel = null; highlight(null); buildShapes(); const all = allReqs(), g = { open: all.filter(e => !DONE[e.q.s]), hot: all.filter(e => isUrgent(e.q)), done: all.filter(e => DONE[e.q.s]) }, l = g[f].sort((a, b) => f === 'done' ? b.q.t - a.q.t : (a.q.until || '9').localeCompare(b.q.until || '9'));
  open('Журнал запросов', segList('j') + `<div class="chips">${[['open', 'Открытые'], ['hot', 'Срочные'], ['done', 'Закрытые']].map(([k, n]) => `<button class="chip${k === f ? ' on' : ''}" data-a="jf" data-v="${k}">${n} ${g[k].length}</button>`).join('')}</div>${l.map(e => reqRow(e, true)).join('') || `<p class="m">${all.length ? 'Здесь пусто.' : 'Здесь появятся запросы записей. Откройте камеру и нажмите «Запросить запись».'}</p>`}`, '', { jf: v => showJournal(v) }, 'tall');
}
const segList = k => `<div class="seg"><button data-a="list" class="${k === 'l' ? 'on' : ''}">Объекты</button><button data-a="journal" class="${k === 'j' ? 'on' : ''}">Журнал${(n => n ? ' · ' + n : '')(allReqs().filter(e => !DONE[e.q.s]).length)}</button></div>`;
function reqForm(o, q, pre) {
  const n = q || { date: iso(new Date()), a: '', b: '', ...pre }, au = d => o.keep && d ? addDays(d, o.keep) : ''; UI.rq = true; UI.dirtyForm = false; let own = !!(q && q.until && q.until !== au(q.date));
  open(q ? 'Изменить запрос' : 'Запросить запись', `<p class="m">${esc(o.title || 'Камера')}</p><label class="f"><span>Дата события</span><input id="rd" type="date" value="${esc(n.date)}"></label><div class="two"><label class="f"><span>С</span><input id="ra" type="time" value="${esc(n.a)}"></label><label class="f"><span>До</span><input id="rb" type="time" value="${esc(n.b)}"></label></div>
    <label class="f"><span>Сколько дней камера хранит записи</span><input id="rk" inputmode="numeric" value="${esc(o.keep || '')}" placeholder="Например, 14. Уточните при звонке"></label><label class="f"><span>Запись хранится до</span><input id="ru" type="date" value="${esc(q ? q.until || '' : au(n.date))}"></label><label class="f"><span>Что нужно найти на записи</span><textarea id="rn">${esc(n.x || '')}</textarea></label>`, `<button class="btn" data-a="close">Отмена</button><button class="btn p w" data-a="ok">Сохранить запрос</button>`, {
    ok: async () => {
      const d = $('#rd').value; if (!d) return toast('Укажите дату события'); const k = parseInt($('#rk').value, 10); if (k > 0 && k < 3700) o.keep = k; const e = q || { id: uid(), t: Date.now(), s: 'new', log: [{ t: Date.now(), s: 'new', w: '', x: '' }] };
      Object.assign(e, { date: d, a: $('#ra').value, b: $('#rb').value, until: $('#ru').value, x: $('#rn').value.trim() }); if (!q) (o.reqs = o.reqs || []).push(e); if (await commit(o)) { UI.rq = false; UI.dirtyForm = false; toast('Запрос сохранён'); showReq(o, e); }
    }
  }, 'half');
  UI.onInput = e => { UI.dirtyForm = true; if (e.target.id === 'ru') own = true; else if (/^r[dk]$/.test(e.target.id) && !own) { const k = parseInt($('#rk').value, 10), d = $('#rd').value; $('#ru').value = k > 0 && k < 3700 && d ? addDays(d, k) : ''; } };
}
function showReq(o, q) {
  UI.list = false; UI.rq = false; UI.sel = o.id; highlight(null); buildShapes(); let st = q.s === 'new' ? 'asked' : q.s; const cl = callList(o);
  open('Запрос записи', `<dl><dt>Камера</dt><dd><button class="lnk" data-a="obj" data-v="${esc(o.id)}">${esc(o.title || 'Камера')}</button></dd><dt>Событие</dt><dd>${esc(whenReq(q))}</dd>${q.x ? `<dt>Найти</dt><dd class="txt">${esc(q.x)}</dd>` : ''}<dt>Статус</dt><dd><b>${RS[q.s]}</b></dd>${q.until ? `<dt>Хранится до</dt><dd>${day(q.until)}</dd>` : ''}</dl>${DONE[q.s] ? '' : `<p class="${isUrgent(q) ? 'bad' : 'm'}">${esc(leftText(q))}</p>`}
    ${cl.length ? '<h3>Кому звонить</h3>' + cl.map(callRow).join('') : '<p class="m s">У камеры не указано, кому звонить. Откройте камеру и добавьте человека или организацию.</p>'}
    <h3>Записать результат</h3><div class="chips">${Object.keys(RS).filter(k => k !== 'new').map(k => `<button class="chip${k === st ? ' on' : ''}" data-a="st" data-v="${k}">${RS[k]}</button>`).join('')}</div>${cl.length ? `<label class="f"><span>С кем говорили</span><select id="lw"><option value="">Не указано</option>${cl.map(c => `<option>${esc(c.n || c.r)}</option>`).join('')}</select></label>` : ''}<label class="f"><span>Что ответили</span><textarea id="lx" style="min-height:64px"></textarea></label><button class="btn p" style="width:100%" data-a="log">Добавить в историю</button>
    <h3>История</h3>${q.log.slice().reverse().map(l => `<div class="li"><span><b>${esc(l.s === 'new' ? 'Запрос создан' : RS[l.s])}</b><span class="m s">${esc([new Date(l.t).toLocaleString('ru', { day: '2-digit', month: '2-digit', year: 'numeric', hour: '2-digit', minute: '2-digit' }), l.w].filter(Boolean).join(' · '))}</span>${l.x ? `<span class="txt s">${esc(l.x)}</span>` : ''}</span></div>`).join('')}`,
    `<button class="btn w" data-a="edq">Изменить</button>${q.until && !DONE[q.s] ? '<button class="btn w" data-a="cal">В календарь</button>' : ''}<button class="btn d" data-a="rmq" aria-label="Удалить запрос">${ic('trash')}</button>`, {
    st: (v, b) => { st = v; UI.dirtyForm = true; b.parentNode.querySelector('.on').classList.remove('on'); b.classList.add('on'); }, edq: () => reqForm(o, q), cal: () => toCalendar(o, q),
    log: async () => { q.log.push({ t: Date.now(), s: st, w: $('#lw') ? $('#lw').value : '', x: $('#lx').value.trim() }); q.s = st; UI.dirtyForm = false; if (await commit(o)) { toast('Записано'); showReq(o, q); } },
    rmq: async () => { if (!await ask('Удалить запрос?', 'Вместе с ним удалится история звонков.', 'Удалить')) return; o.reqs = o.reqs.filter(e => e !== q); if (await commit(o)) { toast('Удалено'); showObj(o); } }
  }, 'half');
  UI.rq = true; UI.dirtyForm = false; UI.onInput = e => { if (e.target.id === 'lx') UI.dirtyForm = !!e.target.value.trim(); };
}
async function toCalendar(o, q) {                                    // напоминание накануне удаления, в 10:00
  const now = new Date(), t = iso(now); let d = addDays(q.until, -1), h = 10; if (d <= t) { d = t; h = Math.max(10, now.getHours() + 1); if (h > 23) h = 23; } const T = v => String(v).replace(/\\/g, '\\\\').replace(/\n/g, '\\n').replace(/([,;])/g, '\\$1'), D = d.replace(/-/g, ''), P = n => String(n).padStart(2, '0');
  const fold = l => { const o = []; let c = '', n = 0; for (const ch of l) { const k = new TextEncoder().encode(ch).length; if (n + k > 73) { o.push(c); c = ' '; n = 1; } c += ch; n += k; } o.push(c); return o.join('\r\n'); };
  const cl = callList(o).filter(c => c.p).map(c => [c.n, c.r, c.p].filter(Boolean).join(', ')).join('\n');
  const ics = ['BEGIN:VCALENDAR', 'VERSION:2.0', 'PRODID:-//Kentron 3D//RU', 'BEGIN:VEVENT', 'UID:' + q.id + '@kentron3d', 'DTSTAMP:' + now.toISOString().replace(/[-:]|\.\d+/g, ''), `DTSTART:${D}T${P(h)}0000`, `DTEND:${D}T${P(h)}3000`, 'SUMMARY:' + T('Забрать запись: ' + (o.title || 'камера')), 'LOCATION:' + T(o.addr || ''), 'DESCRIPTION:' + T(`Запись за ${whenReq(q)}. Хранится до ${day(q.until)}.${cl ? '\nЗвонить: ' + cl : ''}`), 'BEGIN:VALARM', 'ACTION:DISPLAY', 'TRIGGER:PT0S', 'DESCRIPTION:' + T('Забрать запись с камеры'), 'END:VALARM', 'END:VEVENT', 'END:VCALENDAR'].map(fold).join('\r\n') + '\r\n';
  await giveFile(new File([ics], 'zapros-zapisi.ics', { type: 'text/calendar' }));
}
/* Организация из OSM становится моей записью, как только к ней что-то добавляют */
function fromPoi(p) { return { id: uid(), type: 'org', t: Date.now(), p: toLL(p.x, p.y), osm: p.id, title: p.n, addr: p.a || '', cat: p.k || '', phone: p.ph || '', hours: hoursText(p.hr), site: p.w || '', email: p.em || '', floor: p.lv || '' }; }
function linkOsm() { const m = new Map(S.objs.filter(o => o.osm).map(o => [o.osm, o])); for (const p of S.map.p) { const o = m.get(p.id); if (o) p.own = o; else if (p.own) delete p.own; } }
const ROLES = ['Руководитель', 'Администратор', 'Ответственный за камеры', 'Охрана'];
function contactForm(o, poi) {                                       // короткая форма: один человек
  const back = () => poi ? showPoi(poi) : showObj(o); let role = o && o.type === 'camera' ? ROLES[2] : ROLES[(o && (o.contacts || []).length) ? 1 : 0];
  open(o ? o.title || typeOf(o).name : poi.n, `<div class="chips">${ROLES.map(x => `<button class="chip${x === role ? ' on' : ''}" data-a="role" data-v="${x}">${x}</button>`).join('')}</div><label class="f"><span>Должность</span><input id="cr" value="${role}" autocomplete="off"></label><label class="f"><span>Имя</span><input id="cn" autocomplete="off" autocapitalize="words"></label><label class="f"><span>Телефон</span><input id="cp" type="tel" autocomplete="off" placeholder="+374"></label>`, `<button class="btn" data-a="back">Отмена</button><button class="btn p w" data-a="ok">Сохранить контакт</button>`, {
    role: (v, b) => { $('#cr').value = v; body.querySelectorAll('.chip.on').forEach(x => x.classList.remove('on')); b.classList.add('on'); }, back,
    ok: async () => { const c = { id: uid(), n: $('#cn').value.trim(), r: $('#cr').value.trim(), p: $('#cp').value.trim() }; if (!c.n && !c.p) return toast('Введите имя или телефон'); if (!o) o = place(fromPoi(poi)); (o.contacts = o.contacts || []).push(c); if (await commit(o)) { toast('Контакт сохранён'); showObj(o); } }
  }, 'half');
}
function viewPhoto(u) { const v = $('#view'); v.innerHTML = `<img src="${esc(u)}" alt="Фото объекта"><button aria-label="Закрыть">${ic('x')}</button>`; v.hidden = false; v.onclick = () => { v.hidden = true; v.innerHTML = ''; }; }
function showPoi(p, go) {
  if (p.own) return showObj(p.own, go); const place_ = p.s > 0;
  UI.list = false; UI.sel = null; highlight(p.b && p.b.id ? p.b : null); buildShapes(); const rows = [], r = (k, v) => v && rows.push(`<dt>${k}</dt><dd>${v}</dd>`);
  r('Адрес', esc(p.a)); r('Этаж', esc(p.lv)); r('Телефон', p.ph && telLinks(p.ph) + (p.net ? '<br><span class="m s">общий номер сети</span>' : '')); r('Часы', p.hr && hoursHtml(p.hr)); r('Сайт', p.w && siteLink(p.w)); r('Почта', p.em && `<a href="mailto:${esc(p.em.split(/[;,]/)[0])}">${esc(p.em.split(/[;,]/)[0])}</a>`);
  open(p.n, `<p class="m">${esc([p.k || POI[p.c], p.bn && p.bn !== p.n && 'филиал «' + p.bn + '»'].filter(Boolean).join(' · '))}</p><dl>${rows.join('')}</dl>${place_ ? '' : (p.ph && p.hr ? '' : `<p class="m s">${p.ph ? 'Часов работы' : p.hr ? 'Телефона' : 'Телефона и часов работы'} в открытых данных нет.</p>`) + findLink(p.n, p.a) + `<h3>Руководитель и контакты</h3><button class="btn" style="margin-bottom:14px" data-a="con">${ic('plus', 20)}Добавить руководителя</button><p class="m s">Источник: OpenStreetMap${/^\d{4}-\d\d-\d\d$/.test(p.cd || '') ? ', проверено ' + day(p.cd) : ''}. Перед звонком в важном случае сверьте номер.</p>`}`,
    place_ ? '' : `<button class="btn w" data-a="ed">Изменить данные</button><button class="btn p w" data-a="cam">${ic('plus', 20)}Камера</button>`, { con: () => contactForm(null, p), ed: () => { close(true); form(place(fromPoi(p)), true); }, cam: async () => { const o = place(fromPoi(p)); if (await commit(o)) { close(true); create(BASE[1], { x: p.x, y: p.y, z: 4 }, { org: o.id, title: 'Камера: ' + p.n }); } } }, 'half');
  if (go) fly({ x: p.x, y: p.y, z: p.z || 0, d: Math.max(420, (p.z || 0) * 3.5) }, 800, .28);
}
function showBuilding(b, h, go, tab) {
  UI.list = false; UI.sel = null; UI.build = b; highlight(b); buildShapes(); const H1 = heightOf(b), own = S.floors[b.id], fl = own || b.l || Math.max(1, Math.round((H1 - 1) / FLOOR));
  const here = S.objs.filter(o => o.p && (inPoly(b.r, ...o.xy) || b.r[0].some((v, i, r) => i % 2 === 0 && segDist(o.xy[0], o.xy[1], v, r[i + 1], r[(i + 2) % r.length], r[(i + 3) % r.length]) < 6)));
  const mineOrg = here.filter(o => o.type === 'org'), other = here.filter(o => o.type !== 'org'), ps = (S.inB.get(b) || []).map((p, i) => [p, i]).filter(([p]) => !p.own || !mineOrg.includes(p.own)), n = mineOrg.length + ps.length; if (!tab) tab = n ? 'in' : 'about';
  const li = (a, v, i, t, s, ok) => `<button class="li" data-a="${a}" data-v="${esc(v)}">${i}<span><b>${esc(t)}</b><span class="m s">${esc(s)}</span>${ok ? `<span class="s ok">${esc(ok)}</span>` : ''}</span></button>`, st = v => { const o = openNow(v); return o && o.on ? openLabel(v) : ''; };
  const inside = q => { const w = words(q || ''), f = s => w.every(x => s.includes(x)); return mineOrg.filter(o => f(hay(o))).map(o => li('obj', o.id, dotIcon({ color: colorOf(o), icon: 'org' }), o.title || 'Организация', [o.cat, o.floor && 'этаж ' + o.floor, splitTel(o.phone)[0]].filter(Boolean).join(' · '), st(o.hours))).join('') + ps.filter(([p]) => f(p.q)).sort((a, c) => !!c[0].ph - !!a[0].ph || a[0].n.localeCompare(c[0].n, 'ru')).map(([p, i]) => li('poi', i, `<span class="ico" style="background:var(--card);color:var(--ink)">${ic('org', 22)}</span>`, p.n, [p.k || POI[p.c], p.lv && 'этаж ' + p.lv, splitTel(p.ph)[0]].filter(Boolean).join(' · '), st(p.hr))).join('') || '<p class="m">Ничего не нашлось.</p>'; };
  const seg = `<div class="seg" role="tablist"><button data-a="tab" data-v="in" role="tab" aria-selected="${tab === 'in'}" class="${tab === 'in' ? 'on' : ''}">В здании${n ? ' · ' + n : ''}</button><button data-a="tab" data-v="about" role="tab" aria-selected="${tab !== 'in'}" class="${tab === 'in' ? '' : 'on'}">О здании</button></div>`;
  open(b.n || b.a || 'Здание', seg + (tab === 'in' ? (n ? (n > 8 ? '<input id="iq" type="search" autocomplete="off" placeholder="Найти в этом здании" aria-label="Найти в этом здании">' : '') + `<div id="ins">${inside()}</div>` : `<p class="m">В открытых данных нет организаций в этом здании.</p>${findLink('организации', b.a || b.n)}`)
    : `<p class="m">${b.n && b.a ? esc(b.a) + ' · ' : ''}${own ? `Этажей: ${own}` : b.e ? `Высота примерная, ~${Math.round(H1)} м` : b.l ? `Этажей: ${b.l}` : `Высота ${Math.round(H1)} м`}</p>
    ${other.length ? '<h3>Мои объекты здесь</h3>' + other.map(o => li('obj', o.id, dotIcon({ color: colorOf(o), icon: typeOf(o).icon }), o.title || typeOf(o).name, orgOf(o) ? orgOf(o).title : typeOf(o).name)).join('') : ''}
    <label class="f" style="margin-top:12px"><span>Этажность: <b id="fv">${fl}</b></span><input type="range" id="fl" min="1" max="40" value="${clamp(fl, 1, 40)}"></label>`),
    `<button class="btn p w" data-a="here">${ic('plus')}Добавить сюда</button>`, { here: () => pickType(h), tab: v => showBuilding(b, h, false, v), poi: i => showPoi(S.inB.get(b)[+i]) }, tab === 'in' && n > 4 ? 'tall half' : 'half');
  UI.onInput = e => { if (e.target.id === 'iq') { $('#ins').innerHTML = inside(e.target.value); return; } if (e.target.id !== 'fl') return; $('#fv').textContent = e.target.value; if (e.type === 'change') { S.floors[b.id] = +e.target.value; FV++; DB.set('floors', S.floors).catch(() => toast('Не удалось сохранить')); for (const k of new Set(b.hid ? S.map.b.filter(p => p.of === b.id).map(cellKey) : [cellKey(b)])) buildCell(k); highlight(b); S.objs.forEach(place); for (const p of S.inB.get(b) || []) p.z = heightOf(b); buildShapes(); } };
  if (go) fly({ x: b.c[0], y: b.c[1], d: Math.max(380, H1 * 7) }, 800, .32);
}

/* Добавление */
function pickType(h) {
  UI.list = false; highlight(null);
  open('Что добавить?', `<div class="types">${allTypes().filter(t => !h || t.geom === 'point').map(t => `<button data-a="t" data-v="${esc(t.id)}">${dotIcon(t)}${esc(t.name)}</button>`).join('')}<button data-a="nt"><span class="ico" style="background:var(--bg);color:var(--ink)">${ic('plus', 22)}</span>Свой тип</button></div>`, '', {
    t: v => { const t = allTypes().find(t => t.id === v); close(true); if (h) create(t, h); else startDraw(t); }, nt: () => editType(null, () => pickType(h))
  });
}
function startDraw(t, o) {
  UI.draw = { geom: t.geom, color: o ? colorOf(o) : t.color, t, o, pts: [], old: C.p }; UI.sel = null; $('#cross').hidden = false; $('#bar').hidden = true; $('#osm').hidden = true; if (t.geom !== 'point') fly({ p: 0 }, 450); drawBar(); buildShapes();
}
function drawBar() {
  const d = UI.draw, n = d.pts.length / 2, need = d.geom === 'poly' ? 3 : 2, el = $('#place'); el.hidden = false;
  const info = d.geom === 'point' ? `${d.o ? 'Новое место' : esc(d.t.name)}: подведите перекрестие к нужной точке.` : n < need ? `${esc(d.t.name)}: нажимайте на карту, чтобы ставить точки. Нужно не меньше ${need}, стоит ${n}.` : d.geom === 'poly' ? `Точек: ${n}, площадь ${Math.round(Math.abs(area(d.pts))).toLocaleString('ru')} м²` : `Точек: ${n}, длина ${meters(lenOf(d.pts))}`;
  el.innerHTML = `<p>${info}</p><div class="row"><button class="btn" data-a="dc">Отмена</button>${d.geom === 'point' ? '<button class="btn p w" data-a="dok">Поставить здесь</button>' : `<button class="btn" data-a="du" aria-label="Убрать последнюю точку">${ic('undo')}</button><button class="btn w" data-a="dp">Точка</button><button class="btn p" data-a="dok">Готово</button>`}</div>`;
  act = { dc: endDraw, du: () => { d.pts.splice(-2); drawBar(); buildShapes(); }, dp: () => { const g = groundAt(W / 2, H / 2); if (g) addPt(g); },
    dok: async () => {
      if (d.geom === 'point') { const h = spot(W / 2, H / 2); if (!h) return; endDraw(); if (d.o) { d.o.p = toLL(h.x, h.y); d.o.addr = nearAddr(h.x, h.y) || d.o.addr; await commit(d.o); showObj(d.o, true); } else create(d.t, h); }
      else { if (n < need) return toast(`Поставьте не меньше ${need} точек`); const g = []; for (let i = 0; i < d.pts.length; i += 2) g.push(toLL(d.pts[i], d.pts[i + 1])); endDraw(); if (d.o) { d.o.g = g; await commit(d.o); showObj(d.o, true); } else form(place({ id: uid(), type: d.t.id, t: Date.now(), g }), true); }
    } };
}
function addPt(g) { UI.draw.pts.push(Math.round(g[0] * 10) / 10, Math.round(g[1] * 10) / 10); drawBar(); buildShapes(); }
function endDraw() { const d = UI.draw; UI.draw = null; $('#place').hidden = true; $('#cross').hidden = true; $('#bar').hidden = false; $('#osm').hidden = false; act = {}; if (d.geom !== 'point') fly({ p: d.old < .3 ? .9 : d.old }, 450); buildShapes(); }
function create(t, h, more) {
  const o = { id: uid(), type: t.id, t: Date.now(), p: toLL(h.x, h.y), addr: nearAddr(h.x, h.y), ...more };
  if (t.id === 'camera') Object.assign(o, { dir: Math.round(((C.b * 180 / Math.PI) % 360 + 360) % 360), fov: 70, range: 40, height: h.z > 1 ? Math.round(Math.min(h.z, 100)) : 4, status: 'Работает' });
  if (t.id === 'event' || t.id === 'note') { const d = new Date(); o.date = `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, '0')}-${String(d.getDate()).padStart(2, '0')}`; }
  form(place(o), true);
}
async function commit(o) { try { await DB.run('objs', 'readwrite', s => s.put(plain(o))); } catch (e) { toast('Не удалось сохранить: проверьте свободное место'); return false; } place(o); if (!S.objs.includes(o)) { S.objs = S.objs.filter(q => q.id !== o.id); S.objs.push(o); } linkOsm(); refresh(); return true; }

/* Форма объекта */
function form(o, isNew) {
  const t = typeOf(o), has = k => (t.f || []).includes(k); UI.list = false; UI.draft = o; UI.sel = null; UI.dirtyForm = !!isNew; o.addP = o.addP || []; o.delP = o.delP || []; highlight(null);
  const inp = (k, l, a = '') => `<label class="f"><span>${l}</span><input data-k="${k}" value="${esc(o[k])}" autocomplete="off" ${a}></label>`, rng = (k, l, u, a) => `<label class="f"><span>${l}: <b data-o="${k}">${o[k]}</b>${u}</span><input type="range" data-k="${k}" data-n value="${o[k]}" ${a}></label>`;
  const sel = (k, l, v) => `<label class="f"><span>${l}</span><select data-k="${k}">${v.map(x => `<option${x === (o[k] || v[0]) ? ' selected' : ''}>${x}</option>`).join('')}</select></label>`;
  let h = inp('title', t.id === 'org' ? 'Название организации' : 'Название', `placeholder="${esc(t.name)}"`);
  if (has('cam')) h += `` + rng('dir', 'Направление', '°', 'min="0" max="359"') + `<button class="btn" data-a="aim" style="margin:-4px 0 14px">${ic('north', 20)}Как смотрит карта</button><div class="two">${rng('fov', 'Угол', '°', 'min="10" max="360" step="5"')}${rng('range', 'Дальность', ' м', 'min="5" max="200" step="5"')}</div>` + rng('height', 'Высота установки', ' м', 'min="1" max="100"') + sel('status', 'Состояние', ['Работает', 'Не работает', 'Неизвестно']) + inp('owner', 'Кому принадлежит') + inp('keep', 'Сколько дней хранятся записи', 'inputmode="numeric" placeholder="Например, 14"');
  if (has('link')) h += `<span class="lab">Организация</span><div id="lk"></div>`;
  if (has('cat')) h += inp('cat', 'Вид деятельности', 'placeholder="Банк, кафе, клиника…"');
  if (has('date')) h += has('time') ? `<div class="two">${inp('date', 'Дата', 'type="date"')}${inp('time', 'Время', 'type="time"')}</div>` : inp('date', 'Дата', 'type="date"');
  if (has('access')) h += sel('access', 'Доступ', ['Свободный', 'По пропуску', 'Закрыт']);
  if (has('places')) h += inp('places', 'Количество мест', 'inputmode="numeric"');
  if (has('color')) h += `<span class="lab">Цвет</span><div class="sw">${COLORS.map(c => `<button data-a="col" data-v="${c}" class="${colorOf(o) === c ? 'on' : ''}" style="background:${c}" aria-label="Цвет ${c}"></button>`).join('')}</div>`;
  h += `<label class="f"><span>Описание</span><textarea data-k="desc">${esc(o.desc)}</textarea></label>` + inp('addr', 'Адрес');
  if (has('phone')) h += inp('phone', 'Телефон', 'type="tel"'); if (has('email')) h += inp('email', 'Почта', 'type="email" autocapitalize="off"'); if (has('site')) h += inp('site', 'Сайт', 'type="url" autocapitalize="off"'); if (has('hours')) h += inp('hours', 'Часы работы', 'placeholder="Пн–Пт 09:00–18:00; Сб 10:00–15:00"'); if (has('floor')) h += inp('floor', 'Этаж');
  if (has('contacts')) h += `<span class="lab">${t.id === 'camera' ? 'Кому ещё звонить по этой камере' : 'Руководитель и контактные лица'}</span><div id="cons"></div><button class="btn" data-a="con" style="margin-bottom:14px">${ic('plus', 20)}${t.id === 'camera' ? 'Человек' : 'Контакт'}</button>`;
  h += `<label class="f"><span>Метки через запятую</span><input data-k="tags" value="${esc((o.tags || []).join(', '))}" autocomplete="off" autocapitalize="off" placeholder="важное, проверить"></label><span class="lab">Фото</span><div class="ph" id="ph"></div>`;
  const cons = () => { if ($('#cons')) $('#cons').innerHTML = (o.contacts || []).map((c, i) => `<div class="con"><input data-c="${i}.n" placeholder="Имя" aria-label="Имя" value="${esc(c.n)}"><input data-c="${i}.r" placeholder="Должность" aria-label="Должность" value="${esc(c.r)}"><div class="row" style="flex-wrap:nowrap"><input data-c="${i}.p" type="tel" placeholder="Телефон" aria-label="Телефон" value="${esc(c.p)}"><button class="btn d" data-a="uncon" data-v="${i}" aria-label="Убрать контакт">${ic('trash', 20)}</button></div></div>`).join(''); };
  // связь с организацией: сначала ближайшие, потом поиск по всем
  const lk = q => {
    if (!$('#lk')) return; const g = UI.linkPoi ? { title: UI.linkPoi.n, contacts: [], phone: UI.linkPoi.ph } : orgOf(o);
    if (g) { $('#lk').innerHTML = `<div class="con" style="padding-bottom:10px"><div style="display:flex;align-items:center;gap:10px">${dotIcon(BASE[0])}<b style="flex:1;overflow-wrap:anywhere">${esc(g.title || 'Без названия')}</b><button class="btn d" data-a="unlink" aria-label="Убрать связь">${ic('x', 20)}</button></div>${(g.contacts || []).length ? `<label class="f" style="margin:10px 0 0"><span>Кому звонить</span><select id="lc"><option value="">Любой контакт организации</option>${g.contacts.map(c => `<option value="${esc(c.id)}"${c.id === o.con ? ' selected' : ''}>${esc([c.n, c.r].filter(Boolean).join(', '))}</option>`).join('')}</select></label>` : `<p class="m s" style="margin:8px 0 0">${g.phone ? 'Телефон организации: ' + esc(splitTel(g.phone)[0] || g.phone) : 'У организации пока нет телефона и контактов.'}</p>`}</div>`; return; }
    if (q === undefined) $('#lk').innerHTML = '<input id="lq" type="search" autocomplete="off" placeholder="Найти организацию по названию" aria-label="Найти организацию"><div id="lr" style="margin-bottom:14px"></div>'; const w = words(q || ''), f = s => w.every(x => s.includes(x)), D = (x, y) => Math.hypot(x - o.xy[0], y - o.xy[1]);
    const l = [...S.objs.filter(x => x.type === 'org' && (w.length ? f((x.title || '').toLowerCase()) : D(...x.xy) < 80)).map(x => ({ v: 'm' + x.id, n: x.title || 'Без названия', s: x.addr, d: D(...x.xy) - 1e4 })), ...S.map.p.map((p, i) => [p, i]).filter(([p]) => !p.own && !p.s && p.id && (w.length ? f(p.q) : D(p.x, p.y) < 80)).map(([p, i]) => ({ v: 'p' + i, n: p.n, s: [p.k, p.a].filter(Boolean).join(' · '), d: D(p.x, p.y) }))].sort((a, b) => a.d - b.d).slice(0, w.length ? 8 : 4);
    $('#lr').innerHTML = l.map(x => `<button class="li" data-a="link" data-v="${esc(x.v)}"><span><b>${esc(x.n)}</b><span class="m s">${esc(x.s)}</span></span></button>`).join('') || (w.length ? '<p class="m s" style="margin:8px 0 0">Ничего не нашлось. Добавьте организацию на карту и свяжите её потом.</p>' : '');
  };
  UI.linkPoi = null; let old = []; const ph = () => { if (UI.draft === o && $('#ph')) $('#ph').innerHTML = old.filter(p => !o.delP.includes(p.id)).map(p => `<div><img src="${p.u}" alt=""><button class="rm" data-a="rmo" data-v="${esc(p.id)}" aria-label="Убрать фото"><i>${ic('x')}</i></button></div>`).join('') + o.addP.map((p, i) => `<div><img src="${p.u}" alt=""><button class="rm" data-a="rmn" data-v="${i}" aria-label="Убрать фото"><i>${ic('x')}</i></button></div>`).join('') + `<label class="add">${ic('photo')}Добавить<input type="file" id="pf" accept="image/*" multiple></label>`; };
  open(isNew ? 'Новый объект: ' + t.name.toLowerCase() : 'Изменить: ' + t.name.toLowerCase(), h, `<button class="btn" data-a="close">Отмена</button><button class="btn p w" data-a="save">Сохранить</button>`, {
    aim: () => { o.dir = Math.round(((C.b * 180 / Math.PI) % 360 + 360) % 360); $('[data-k=dir]').value = o.dir; $('[data-o=dir]').textContent = o.dir; buildShapes(); },
    col: (v, b) => { o.color = v; body.querySelectorAll('.sw .on').forEach(x => x.classList.remove('on')); b.classList.add('on'); buildShapes(); },
    link: v => { UI.dirtyForm = true; delete o.con; if (v[0] === 'm') o.org = v.slice(1); else UI.linkPoi = S.map.p[+v.slice(1)]; lk(); }, unlink: () => { UI.dirtyForm = true; UI.linkPoi = null; delete o.org; delete o.con; lk(); },
    con: () => { (o.contacts = o.contacts || []).push({ id: uid(), n: '', r: t.id === 'org' && !o.contacts.length ? ROLES[0] : '', p: '' }); cons(); }, uncon: v => { o.contacts.splice(+v, 1); cons(); }, rmo: v => { o.delP.push(v); ph(); }, rmn: v => { o.addP.splice(+v, 1); ph(); },
    save: async (v, b) => {
      b.disabled = true; if (UI.linkPoi) { const g = place(fromPoi(UI.linkPoi)); if (!await commit(g)) { b.disabled = false; return; } o.org = g.id; UI.linkPoi = null; } o.contacts = (o.contacts || []).filter(c => c.n || c.p); if (!o.contacts.length) delete o.contacts; if (has('cam')) { o.status = o.status || 'Работает'; const k = parseInt(o.keep, 10); if (k > 0 && k < 3700) o.keep = k; else delete o.keep; } if (has('access')) o.access = o.access || 'Свободный';
      try { for (const p of o.addP) await DB.run('photos', 'readwrite', s => s.put({ id: uid(), obj: o.id, b: p.b })); for (const id of o.delP) await DB.run('photos', 'readwrite', s => s.delete(id)); } catch (e) { b.disabled = false; return toast('Фото не сохранились: проверьте свободное место'); }
      o.ph = (await photosOf(o.id)).length; o.addP = []; o.delP = []; if (!await commit(o)) { b.disabled = false; return; }
      UI.dirtyForm = false; UI.draft = null; freeUrls(); if (!pass(o)) toast('Сохранено, но скрыто фильтром'); else toast('Сохранено'); showObj(o, true);
    }
  }, has('cam') ? 'half' : '');
  cons(); lk(); ph(); if (o.ph) photosOf(o.id).then(p => { old = p.map(q => ({ id: q.id, u: purl(q.b) })); ph(); });
  UI.onInput = async e => {
    const el = e.target; if (el.id === 'lq') return e.type === 'input' ? lk(el.value) : undefined; UI.dirtyForm = true; if (el.id === 'lc') { if (el.value) o.con = el.value; else delete o.con; return; } if (el.id === 'pf') { if (e.type !== 'change') return; const fs = [...el.files]; for (const f of fs) { try { const b = await shrink(f); o.addP.push({ b, u: purl(b) }); } catch (x) { toast('Этот файл не открывается как фото'); } } return ph(); }
    if (el.dataset.c) { const [i, k] = el.dataset.c.split('.'); o.contacts[+i][k] = el.value.trim(); return; } const k = el.dataset.k; if (!k) return;
    if (k === 'tags') o.tags = [...new Set(el.value.split(',').map(s => s.trim().replace(/^#/, '')).filter(Boolean))]; else o[k] = 'n' in el.dataset ? +el.value : el.value.trim();
    const l = body.querySelector(`[data-o=${k}]`); if (l) l.textContent = el.value; if ('n' in el.dataset) { place(o); buildShapes(); }
  };
  buildShapes(); fly({ x: o.xy[0], y: o.xy[1], z: o.z, d: has('cam') ? 380 : C.d }, 500, has('cam') ? .22 : .12);
}

/* Свои типы */
function editType(t, back) {
  const n = t ? { ...t } : { id: 'c' + uid(), name: '', icon: 'star', color: COLORS[4], geom: 'point', f: ['date'] };
  open(t ? 'Изменить тип' : 'Свой тип', `<label class="f"><span>Название</span><input id="tn" value="${esc(n.name)}" placeholder="Например: банкомат" autocomplete="off"></label><span class="lab">Цвет</span><div class="sw" id="tc">${COLORS.map(c => `<button data-a="c" data-v="${c}" class="${n.color === c ? 'on' : ''}" style="background:${c}" aria-label="Цвет ${c}"></button>`).join('')}</div><span class="lab">Значок</span><div class="sw k" id="ti">${ICONS.map(i => `<button data-a="i" data-v="${i}" class="${n.icon === i ? 'on' : ''}" aria-label="Значок ${i}">${ic(i)}</button>`).join('')}</div>`,
    `${t ? `<button class="btn d" data-a="rm" aria-label="Удалить тип">${ic('trash')}</button>` : ''}<button class="btn p w" data-a="ok">Сохранить тип</button>`, {
    c: (v, b) => { n.color = v; $('#tc .on').classList.remove('on'); b.classList.add('on'); }, i: (v, b) => { n.icon = v; $('#ti .on').classList.remove('on'); b.classList.add('on'); },
    ok: async () => { n.name = $('#tn').value.trim(); if (!n.name) return toast('Введите название типа'); n.many = n.name; S.types = t ? S.types.map(x => x.id === t.id ? n : x) : [...S.types, n]; await DB.set('types', S.types); refresh(); back(); },
    rm: async () => { if (S.objs.some(o => o.type === t.id)) return toast('Сначала удалите объекты этого типа'); S.types = S.types.filter(x => x.id !== t.id); await DB.set('types', S.types); refresh(); back(); }
  });
}

/* Настройки и резервная копия */
async function showMore() {
  UI.list = false; const sw = (k, l) => `<button class="tg${S.set[k] ? ' on' : ''}" data-a="sw" data-v="${k}" role="switch" aria-checked="${!!S.set[k]}">${l}<i></i></button>`;
  let ready = false; try { ready = !!(await caches.match('app.js')); } catch (e) { }
  open('Настройки', `<div class="seg">${[['auto', 'Как в системе'], ['light', 'День'], ['dark', 'Ночь']].map(([k, l]) => `<button data-a="th" data-v="${k}" class="${S.set.theme === k ? 'on' : ''}">${l}</button>`).join('')}</div>
    ${sw('mine', 'Мои объекты на карте')}${sw('labels', 'Подписи улиц и зданий')}${sw('poi', 'Места из OpenStreetMap')}${sw('vis', 'Обзор камер с учётом зданий')}${sw('shadow', 'Тени зданий')}
    <h3>Резервная копия</h3><p class="m s">Объекты и фото хранятся только на этом iPhone. Если удалить приложение, они пропадут, поэтому сохраняйте копию в Файлы или iCloud.</p><div class="row"><button class="btn p w" data-a="exp">Сохранить</button><label class="btn w">Загрузить<input type="file" id="imp" accept=".json,application/json"></label></div>
    ${S.types.length ? '<h3>Свои типы</h3>' + S.types.map(t => `<button class="li" data-a="et" data-v="${esc(t.id)}">${dotIcon(t)}<span><b>${esc(t.name)}</b></span>${ic('right', 20)}</button>`).join('') : ''}
    <h3>Карта</h3><p class="m s">Скачана ${new Date(S.map.date).toLocaleDateString('ru')}. Зданий: ${S.map.b.length.toLocaleString('ru')}, из них с указанной высотой ${S.map.b.filter(b => !b.e).length.toLocaleString('ru')}. ${ready ? 'Приложение готово к работе без интернета.' : 'Приложение ещё не сохранилось для работы без интернета: откройте его один раз с сетью.'}</p><button class="btn" data-a="upd">Обновить карту</button>
    <h3>Управление</h3><p class="m s">Один палец двигает карту. Двумя пальцами: развести — приблизить, повернуть — вращать, провести вверх или вниз — наклонить. Нажмите на здание, чтобы открыть его. Удерживайте палец, чтобы добавить объект.</p><p class="m s">Данные карты © участники OpenStreetMap, лицензия ODbL.</p>`, '', {
    sw: async v => { S.set[v] = !S.set[v]; saveSet(); refresh(); const y = body.scrollTop; await showMore(); body.scrollTop = y; }, th: v => { S.set.theme = v; saveSet(); theme(); showMore(); }, et: v => editType(S.types.find(t => t.id === v), showMore), exp: exportAll,
    upd: async () => { if (!navigator.onLine) return toast('Нужен интернет'); if (await ask('Обновить карту?', 'Скачается свежая карта. Ваши объекты останутся на месте.', 'Обновить')) { close(); intro(true); } }
  }, 'tall');
  UI.onInput = e => { if (e.target.id === 'imp' && e.type === 'change' && e.target.files[0]) importAll(e.target.files[0]); };
}
const b64 = b => new Promise(r => { const f = new FileReader(); f.onload = () => r(f.result.split(',')[1]); f.readAsDataURL(new Blob([b])); });
async function exportAll() {
  const photos = []; for (const p of await DB.run('photos', 'readonly', s => s.getAll())) photos.push({ id: p.id, obj: p.obj, b: await b64(p.b) });
  const d = new Date(), name = `kentron3d-${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, '0')}-${String(d.getDate()).padStart(2, '0')}.json`, f = new File([JSON.stringify({ app: 'kentron3d', v: 1, types: S.types, floors: S.floors, objs: S.objs.map(plain), photos })], name, { type: 'application/json' });
  await giveFile(f);
}
async function giveFile(f) {
  if (navigator.canShare && navigator.canShare({ files: [f] })) { try { await navigator.share({ files: [f] }); return; } catch (e) { if (e.name === 'AbortError') return; } }
  const a = document.createElement('a'); a.href = URL.createObjectURL(f); a.download = f.name; a.click(); setTimeout(() => URL.revokeObjectURL(a.href), 30000);
}
function checkObj(o) {                                               // копия могла быть изменена, поэтому каждое поле проверяется
  const s = v => typeof v === 'string' ? v.slice(0, 5000) : undefined, ll = p => Array.isArray(p) && isFinite(p[0]) && isFinite(p[1]) ? [+p[0], +p[1]] : null, col = c => /^#[0-9a-f]{6}$/i.test(c || '') ? c : undefined;
  if (!o || typeof o.id !== 'string' || typeof o.type !== 'string') return null; const r = { id: o.id.slice(0, 60), type: o.type.slice(0, 60), t: +o.t || Date.now(), ph: +o.ph || 0 }; for (const k of ['osm', 'org', 'con']) if (typeof o[k] === 'string') r[k] = o[k].slice(0, 60);
  if (Array.isArray(o.g)) { r.g = o.g.map(ll).filter(Boolean); if (r.g.length < 2) return null; } else if (!(r.p = ll(o.p))) return null;
  for (const k of ['title', 'desc', 'addr', 'cat', 'phone', 'site', 'hours', 'time', 'access', 'places', 'status', 'owner', 'email', 'floor']) if (s(o[k])) r[k] = s(o[k]); if (/^\d{4}-\d\d-\d\d$/.test(o.date || '')) r.date = o.date; if (col(o.color)) r.color = o.color;
  for (const [k, a, b, d] of [['dir', 0, 360, 0], ['fov', 10, 360, 70], ['range', 1, 1000, 40], ['height', 0, 300, 4]]) if (o.type === 'camera') r[k] = clamp(isFinite(o[k]) ? +o[k] : d, a, b);
  if (o.type === 'camera') { const k = parseInt(o.keep, 10), D = v => /^\d{4}-\d\d-\d\d$/.test(v || '') ? v : '', H2 = v => /^\d\d:\d\d$/.test(v || '') ? v : ''; if (k > 0 && k < 3700) r.keep = k; if (Array.isArray(o.reqs)) r.reqs = o.reqs.filter(q => q && D(q.date)).map(q => ({ id: typeof q.id === 'string' && !q.id.includes('|') ? q.id.slice(0, 60) : uid(), t: +q.t || Date.now(), s: RS[q.s] ? q.s : 'new', date: q.date, a: H2(q.a), b: H2(q.b), until: D(q.until), x: s(q.x) || '', log: (Array.isArray(q.log) ? q.log : []).filter(l => l && RS[l.s]).map(l => ({ t: +l.t || Date.now(), s: l.s, w: s(l.w) || '', x: s(l.x) || '' })) })); }
  if (Array.isArray(o.tags)) r.tags = o.tags.map(s).filter(Boolean); if (Array.isArray(o.contacts)) r.contacts = o.contacts.map(c => ({ id: typeof c.id === 'string' ? c.id.slice(0, 60) : uid(), n: s(c.n) || '', r: s(c.r) || '', p: s(c.p) || '' })); return r;
}
async function importAll(file) {
  try {
    const d = JSON.parse(await file.text()); if (d.app !== 'kentron3d' || !Array.isArray(d.objs)) throw 0; const os = d.objs.map(checkObj).filter(Boolean);
    if (!await ask('Загрузить копию?', `В файле объектов: ${os.length}. Они добавятся к вашим; совпадающие заменятся.`, 'Загрузить')) return;
    for (const t of d.types || []) if (t && typeof t.id === 'string' && /^c\w+$/.test(t.id) && t.name && /^#[0-9a-f]{6}$/i.test(t.color)) { const n = { id: t.id, name: String(t.name).slice(0, 80), many: String(t.name).slice(0, 80), icon: IC[t.icon] ? t.icon : 'pin', color: t.color, geom: 'point', f: ['date'] }; S.types = [...S.types.filter(x => x.id !== n.id), n]; }
    await DB.set('types', S.types); for (const [k, v] of Object.entries(d.floors || {})) if (+v > 0 && +v <= 60) S.floors[k] = +v; await DB.set('floors', S.floors); FV++;
    for (const p of d.photos || []) if (p && typeof p.b === 'string') await DB.run('photos', 'readwrite', s => s.put({ id: String(p.id), obj: String(p.obj), b: Uint8Array.from(atob(p.b), c => c.charCodeAt(0)).buffer }));
    for (const o of os) { await DB.run('objs', 'readwrite', s => s.put(o)); S.objs = S.objs.filter(q => q.id !== o.id); S.objs.push(o); } buildCity(); S.objs.forEach(place); linkOsm(); close(); refresh(); toast(`Загружено объектов: ${os.length}`);
  } catch (e) { toast('Это не файл резервной копии Кентрон 3D'); }
}

/* ───────── 11. Запуск ───────── */
function theme() { dark = S.set.theme === 'dark' || (S.set.theme === 'auto' && matchMedia('(prefers-color-scheme:dark)').matches); document.documentElement.dataset.theme = dark ? 'dark' : 'light'; $('meta[name=theme-color]').content = dark ? '#1b171d' : '#efe6dc'; clearSprites(); relabel(); }
matchMedia('(prefers-color-scheme:dark)').addEventListener('change', theme);
const ART = (() => { let s = ''; const b = (x, y, w, h, c) => `<path fill="${c[0]}" d="M${x} ${y}v${-h}l${w} ${w / 2}v${h}z"/><path fill="${c[1]}" d="M${x + w} ${y + w / 2}v${-h}l${w} ${-w / 2}v${h}z"/><path fill="${c[2]}" d="M${x} ${y - h}l${w} ${-w / 2}l${w} ${w / 2}l${-w} ${w / 2}z"/>`; const T = [['#d98f78', '#c27460', '#f3c0a8'], ['#e3a68c', '#cb8670', '#f8d3bd'], ['#cf7f6c', '#b26454', '#eaae97']]; let k = 0; for (let r = 0; r < 8; r++) for (let c = 0; c < 6; c++) { const x = c * 88 - 50 + (r % 2) * 44, y = 118 + r * 24; k = (k * 7 + r * 5 + c * 3 + 1) % 11; s += b(x, y, 34, 18 + k * 9, T[k % 3]); } return `<svg class="art" viewBox="0 0 400 300" preserveAspectRatio="xMidYMid slice" aria-hidden="true"><path fill="#b4574d" d="M0 0h400v300H0z"/><path fill="#f6d9c4" d="M70 96L132 34l22 20 38-36 66 78z"/><path fill="#fff" d="M192 18l-19 18 12 5 8-5 10 7 8-3z"/>${s}</svg>`; })();
function intro(update) {
  const el = $('#intro'), ios = /iP(hone|ad|od)/.test(navigator.userAgent) || (/Mac/.test(navigator.userAgent) && navigator.maxTouchPoints > 1), app = navigator.standalone || matchMedia('(display-mode:standalone)').matches;
  const paint = h => { el.innerHTML = ART + `<section>${h}</section>`; el.hidden = false; };
  const load = () => {
    paint(`<h1>Кентрон 3D</h1><p>Карта центра Еревана с объёмными зданиями, вашими объектами и работой без интернета.</p><p class="m">Один раз нужен интернет, чтобы скачать карту.</p><div id="pg"></div><button class="btn p" data-a="go">${update ? 'Обновить карту' : 'Скачать карту'}</button>${update ? '<button class="btn" data-a="no">Отмена</button>' : ''}`);
    act = { no: () => { el.hidden = true; act = {}; }, go: async (v, b) => { b.hidden = true; const say = (s, k) => { $('#pg').innerHTML = `<p aria-live="polite">${esc(s)}</p><progress max="1" value="${k}"></progress>`; };
      try { const m = await downloadMap(say); say('Сохраняю на телефон…', .92); await tick(); await DB.set('map', m); if (navigator.storage && navigator.storage.persist) navigator.storage.persist().catch(() => { }); say('Почти готово…', .97); await tick(); start(m); act = {}; el.hidden = true; }
      catch (e) { $('#pg').innerHTML = `<p style="color:var(--acc);font-weight:600">${esc(/[а-я]/i.test(e.message) ? e.message : 'Не получилось скачать карту. Проверьте интернет и свободное место, затем попробуйте ещё раз.')}</p>`; b.hidden = false; b.textContent = 'Попробовать ещё раз'; } } };
  };
  if (ios && !app && !update) { paint(`<h1>Установите на экран «Домой»</h1><ol><li>Нажмите «Поделиться» в Safari.</li><li>Выберите «На экран „Домой“».</li><li>Откройте «Кентрон 3D» с нового значка и скачайте карту там.</li></ol><p class="m s">У приложения со значка своя память: карта и объекты из Safari в него не перейдут.</p><button class="btn" data-a="skip">Попробовать в Safari</button>`); act = { skip: load }; } else load();
}
function start(m) {
  S.map = m; GRID = buildGrid(m.b); m.lm = m.b.filter(b => b.n && !b.of && (b.sp || b.ar > 250)).sort((a, b) => b.sp - a.sp || b.ar - a.ar); S.streetsByRank = [...m.streets].sort((a, b) => a.c - b.c);
  const ids = new Map(m.b.map(b => [b.id, b])), lm = new Set(m.lm); S.inB = new Map(); S.bins = new Map(); const bin = (x, y) => { const k = Math.floor(x / LZ) + ':' + Math.floor(y / LZ); let l = S.bins.get(k); if (!l) S.bins.set(k, l = [[], []]); return l; };
  const nearB = (x, y) => { let r = findAt(m.b, GRID, x, y), bd = 6; if (!r) for (let i = -1; i < 2; i++) for (let j = -1; j < 2; j++) for (const k of GRID.get(Math.floor(x / CELL + i) + ':' + Math.floor(y / CELL + j)) || []) { const b = m.b[k]; if (x < b.x[0] - 6 || x > b.x[2] + 6 || y < b.x[1] - 6 || y > b.x[3] + 6) continue; const q = b.r[0]; for (let n = 0; n < q.length; n += 2) { const d = segDist(x, y, q[n], q[n + 1], q[(n + 2) % q.length], q[(n + 3) % q.length]); if (d < bd) { bd = d; r = b; } } } return r && r.of ? ids.get(r.of) || r : r; };
  for (const p of m.p) { if (p.s) continue; const b = p.bid ? ids.get(p.bid) : nearB(p.x, p.y); if (b) { p.b = b; p.z = heightOf(b); if (!p.a) p.a = b.a; if (b.n === p.n && lm.has(b)) p.dup = 1; let l = S.inB.get(b); if (!l) S.inB.set(b, l = []); l.push(p); } else p.z = 0; }
  S.big = m.p.filter(p => p.s > 12000 || p.c === 'm'); for (const p of m.p) if (!(p.s > 12000 || p.c === 'm')) bin(p.x, p.y)[0].push(p); for (const b of m.b) if (b.u) bin(b.c[0], b.c[1])[1].push(b);
  S.objs.forEach(place); linkOsm(); buildGround(); buildCity(); buildShapes(); $('#ui').hidden = false; chrome(); resize();
  if (m.v !== 2 && navigator.onLine) ask('Обновить карту?', 'В новой карте есть телефоны и часы работы организаций. Ваши объекты останутся на месте.', 'Обновить', 'Позже').then(y => y && intro(true));
}
(async () => {
  if ('serviceWorker' in navigator) { const had = !!navigator.serviceWorker.controller; navigator.serviceWorker.register('sw.js').catch(() => { }); navigator.serviceWorker.addEventListener('controllerchange', () => { if (had && !UI.draft && !UI.draw) location.reload(); }); }
  resize(); if (!initGL()) { document.body.innerHTML = '<p style="padding:40px 20px">Для трёхмерной карты нужна iOS 15 или новее.</p>'; return; }
  let map; try { await DB.open(); map = await DB.get('map'); Object.assign(S.set, await DB.get('settings')); S.types = await DB.get('types') || []; S.floors = await DB.get('floors') || {}; S.objs = await DB.run('objs', 'readonly', s => s.getAll()); } catch (e) { toast('Память браузера недоступна. Выключите частный доступ.'); }
  theme(); requestAnimationFrame(loop); if (map) start(map); else intro();
})();
