'use strict';
/* Кентрон 3D: офлайн-карта центра Еревана на данных OpenStreetMap.
   Разделы: 1 настройки · 2 геометрия · 3 разбор OSM · 4 загрузка · 5 база на телефоне
            6 WebGL · 7 камера и жесты · 8 подписи и метки · 9 объекты · 10 интерфейс · 11 запуск */

/* ───────── 1. Настройки ───────── */
const LAT0 = 40.181, LON0 = 44.5125;
const KY = 111035, KX = 111413 * Math.cos(LAT0 * Math.PI / 180) - 93;
const toXY = (lat, lon) => [(lon - LON0) * KX, (lat - LAT0) * KY];
const toLL = (x, y) => [+(LAT0 + y / KY).toFixed(7), +(LON0 + x / KX).toFixed(7)];
// Вся карта и участок с подробностями: прямоугольники, центр и полуразмеры в метрах, b — поворот. Чтобы сменить границы, правьте только эти две строки
const AREA = { x: -170, y: 0, b: 0, hw: 2593, hh: 2665 };
const ZONE = { x: 928, y: 380, b: -.752, hw: 545, hh: 1090 };
const toRect = (A, x, y) => { const a = x - A.x, c = y - A.y, k = Math.cos(A.b), q = Math.sin(A.b); return [a * k - c * q, a * q + c * k]; }, fromRect = (A, u, v) => { const k = Math.cos(A.b), q = Math.sin(A.b); return [A.x + u * k + v * q, A.y - u * q + v * k]; };
const toArea = (x, y) => toRect(AREA, x, y), fromArea = (u, v) => fromRect(AREA, u, v);
const inRect = (A, x, y, m) => { const [u, v] = toRect(A, x, y); return Math.abs(u) <= A.hw + m && Math.abs(v) <= A.hh + m; }, inArea = (x, y, m = 0) => inRect(AREA, x, y, m), inZone = (x, y) => inRect(ZONE, x, y, 0);
const near = (r, m = 40) => { let a = 1e9, b = 1e9, c = -1e9, d = -1e9; for (let i = 0; i < r.length; i += 2) { const [u, v] = toArea(r[i], r[i + 1]); a = Math.min(a, u); c = Math.max(c, u); b = Math.min(b, v); d = Math.max(d, v); } return a < AREA.hw + m && c > -AREA.hw - m && b < AREA.hh + m && d > -AREA.hh - m; };
const BOX = (() => { const p = [[-1, -1], [1, -1], [1, 1], [-1, 1]].map(([a, b]) => toLL(...fromArea(a * (AREA.hw + 40), b * (AREA.hh + 40)))), y = p.map(q => q[0]), x = p.map(q => q[1]); return [Math.min(...y), Math.min(...x), Math.max(...y), Math.max(...x)].map(v => +v.toFixed(5)); })();   // юг, запад, север, восток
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
  hotel: 'Гостиница', hostel: 'Хостел', guest_house: 'Гостевой дом', apartment: 'Апартаменты', museum: 'Музей', gallery: 'Галерея', attraction: 'Достопримечательность', artwork: 'Памятник искусства', information: 'Информация', viewpoint: 'Смотровая площадка', monument: 'Памятник', memorial: 'Мемориал', fitness_centre: 'Фитнес', sports_centre: 'Спортцентр', stadium: 'Стадион', park: 'Парк', garden: 'Сад', playground: 'Детская площадка', laboratory: 'Лаборатория', psychotherapist: 'Психотерапевт', physiotherapist: 'Физиотерапевт',
  centre: 'Медицинский центр', doctor: 'Врачи', rehabilitation: 'Реабилитация', optometrist: 'Оптика', childcare: 'Детский центр', social_facility: 'Социальный центр', training: 'Учебный центр', prep_school: 'Учебный центр', dancing_school: 'Школа танцев', ice_cream: 'Мороженое', food_court: 'Фуд-корт', money_transfer: 'Денежные переводы', events_venue: 'Зал для мероприятий', conference_centre: 'Конференц-центр', studio: 'Студия', internet_cafe: 'Интернет-кафе', bus_station: 'Автостанция', taxi: 'Такси',
  greengrocer: 'Овощи и фрукты', butcher: 'Мясо', beverages: 'Напитки', coffee: 'Кофе', tea: 'Чай', deli: 'Деликатесы', chemist: 'Бытовая химия', fabric: 'Ткани', boutique: 'Бутик', kiosk: 'Киоск', variety_store: 'Товары для дома', houseware: 'Посуда', pet: 'Зоотовары', interior_decoration: 'Интерьер', medical_supply: 'Медтовары', musical_instrument: 'Музыкальные инструменты', bicycle: 'Велосипеды', ticket: 'Билеты', car: 'Автосалон', car_parts: 'Автозапчасти', fashion_accessories: 'Аксессуары', leather: 'Кожа', second_hand: 'Секонд-хенд' };
const NONAME = /^(kindergarten|school|clinic|hospital|doctors|dentist|pharmacy|bank|atm|police|post_office|fuel)$/;
// Категории для поиска: r — по виду деятельности, q — по названию, если вид в данных не указан
const CATS = [
  { id: 'med', n: 'Медцентры', i: 'med', c: '#c4322f', r: /клиник|больниц|стоматолог|врач|медцентр|медицинск|лаборатори|терапевт|реабилитац|диагност|роддом/, q: /медицин|клиник|стомат|medical|clinic|dental|hospital|բժշկ|կլինիկ|ատամ|հիվանդանոց/ },
  { id: 'pharm', n: 'Аптеки', i: 'pill', c: '#1f8a5b', r: /аптек/, q: /аптек|pharm|դեղատ/ },
  { id: 'kid', n: 'Детские сады', i: 'kid', c: '#c2187a', r: /детск\S* сад|детсад|ясли|детск\S* центр/, q: /детский сад|детсад|kindergarten|մանկապարտեզ/ },
  { id: 'school', n: 'Школы', i: 'cap', c: '#3a49c4', r: /^(?!.*(авто|музык|язык|танц|худож|спорт)).*(школ|гимнази|лице[йя])/, q: /^(?!.*(музык|язык|спорт|худож|music|dance|art|language|sport|երաժշտ|մարզ|արվեստ)).*(школа|school|դպրոց|гимнази)/ },
  { id: 'edu', n: 'Вузы и курсы', i: 'book', c: '#5b3fb0', r: /университет|колледж|институт|академи|школ|учебн|курс|библиотек/, q: /университет|институт|academy|university|college|համալսարան|ինստիտուտ|քոլեջ/ },
  { id: 'bank', n: 'Банки и обмен', i: 'bank', c: '#19794f', r: /банк|обмен валют|ломбард|кредит|финанс|платёжн|переводы/, q: /bank|банк|բանկ/ },
  { id: 'law', n: 'Юристы, нотариусы', i: 'law', c: '#2f4b7c', r: /юрист|адвокат|нотари|юридич/, q: /юрид|адвокат|нотари|\blaw|legal|attorney|իրավաբան|փաստաբան|նոտար/ },
  { id: 'gov', n: 'Госучреждения', i: 'flag', c: '#5c5350', r: /государств|администрац|^суд|полици|посольств|дипломат|министерств|почта|ведомств/, q: /министерств|ministry|նախարար|ոստիկան|դատարան/ },
  { id: 'food', n: 'Кафе и рестораны', i: 'food', c: '#c25a00', r: /кафе|ресторан|питани|^бар$|^паб$|ночной клуб|фуд-корт|мороженое|кофейн|столов/ },
  { id: 'hotel', n: 'Гостиницы', i: 'bed', c: '#1d5fbf', r: /гостини|хостел|гостевой|апартамент|отель/ },
  { id: 'groc', n: 'Продукты', i: 'basket', c: '#5d7a12', r: /супермаркет|продукт|пекарн|кондитер|овощ|мясо|напитк|^вино|алкогол|кофе|^чай|деликатес|рынок|табак/ },
  { id: 'shop', n: 'Магазины', i: 'bag', c: '#8a3fa0', r: /одежд|обувь|магазин|торгов|универмаг|электроник|оптика|книг|подарк|цветы|мебель|товары|бутик/ },
  { id: 'beauty', n: 'Красота', i: 'cut', c: '#b8437a', r: /парикмах|красот|массаж|тату|барбер/ },
  { id: 'sport', n: 'Спорт', i: 'gym', c: '#0b7685', r: /фитнес|спортцентр|стадион|спортив/ },
  { id: 'auto', n: 'Авто', i: 'car', c: '#46616f', r: /заправк|парковк|автомойк|автосервис|автосалон|автозапч|прокат авто|такси/ },
  { id: 'cult', n: 'Культура', i: 'star', c: '#a8741a', r: /музей|театр|кинотеатр|галере|памятн|мемориал|достоприм|искусств|мероприят|смотров/ },
  { id: 'church', n: 'Храмы', i: 'church', c: '#7a5a3a', r: /храм|церков|часовн/ },
  { id: 'office', n: 'Офисы и услуги', i: 'case', c: '#6b5a52', r: /компани|страхован|недвижим|бухгалт|архитект|редакц|ателье|химчист|прачеч|копицентр|фотоусл|ветеринар/ }];
const CAT = Object.fromEntries(CATS.map(c => [c.id, c]));
function catOf(k, name, c) {
  const t = (k || '').toLowerCase(), n = (name || '').toLowerCase(), a = t && CATS.find(x => x.r.test(t)); if (c === 'm') return ''; if (a && a.id !== 'office') return a.id;
  const b = c === 's' ? null : CATS.find(x => x.q && x.q.test(n)); return b ? b.id : a ? a.id : c === 's' ? 'shop' : c === 't' ? 'cult' : c === 'g' ? 'sport' : 'office';
}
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
const FENCE = /^(fence|wall|retaining_wall|city_wall|hedge|guard_rail|jersey_barrier|cable_barrier|yes)$/;
// Входы, ворота и шлагбаумы: [x, y, вид, номер подъезда, закрыто]. Вид: s подъезд, m главный вход, e вход, g ворота, l шлагбаум
function doorOf(t, x, y) {
  let k = '';
  if (t.entrance) { if (/^(no|emergency|exit|service|garage)$/.test(t.entrance)) return null; k = t.entrance === 'staircase' ? 's' : t.entrance === 'main' ? 'm' : 'e'; if (t.ref && k === 'e') k = 's'; }
  else if (t.barrier === 'lift_gate') k = 'l'; else if (/^(gate|swing_gate|sliding_gate|wicket_gate)$/.test(t.barrier || '')) k = 'g'; else return null;
  const r1 = v => Math.round(v * 10) / 10;
  return [r1(x), r1(y), k, k === 'g' || k === 'l' ? '' : String(t.ref || t['addr:flats'] || '').slice(0, 6), t.locked === 'yes' || /^(private|no)$/.test(t.access || '') ? 1 : 0];
}
function compileOSM(elements) {
  const nodes = new Map(), ways = new Map(), rels = new Map();
  for (const e of elements) {
    if (e.type === 'node') { const o = nodes.get(e.id); if (o) { if (e.tags && !o.t) o.t = e.tags; } else { const [x, y] = toXY(e.lat, e.lon); nodes.set(e.id, { x: Math.round(x * 10) / 10, y: Math.round(y * 10) / 10, t: e.tags }); } }
    else if (e.type === 'way') { const o = ways.get(e.id); if (!o || (e.tags && !o.tags)) ways.set(e.id, e); }
    else if (e.type === 'relation') rels.set(e.id, e);
  }
  const line = w => { const o = []; for (const id of w.nodes || []) { const n = nodes.get(id); if (!n) continue; const l = o.length; if (l && o[l - 2] === n.x && o[l - 1] === n.y) continue; o.push(n.x, n.y); } return o; };
  const M = { b: [], g: [], r: [], p: [], streets: [], f: [], n: [], x: [], e: [], d: [], date: Date.now(), v: 4 }, ruStreet = new Map();
  for (const w of ways.values()) { const t = w.tags; if (t && t.highway && t.name) for (const k of ['name', 'name:en', 'name:hy', 'name:ru']) if (t[k]) ruStreet.set(t[k], nm(t)); }
  const addr = t => { const s = t['addr:street:ru'] || ruStreet.get(t['addr:street']) || t['addr:street'] || t['addr:place'] || '', n = t['addr:housenumber'] || ''; return s && n ? s + ', ' + n : s || n; };
  const parts = [];
  const orgs = new Set(), org = (id, t, x, y, bid) => {
    const k = kindOf(t), n = nm(t) || (NONAME.test(t.amenity || '') ? [k, t.operator || t.brand].filter(Boolean).join(' ') : ''); if (!n || orgs.has(id) || !inArea(x, y)) return; orgs.add(id); if (!inZone(x, y)) { const o = { id, x, y, n, q: allNames(t), c: clsOf(t), k: '', o: 1, s: 0 }; if (bid) o.bid = bid; o.g = catOf(k, o.q, o.c); M.p.push(o); return; } const o = { id, x, y, n, q: allNames(t) + ' ' + k.toLowerCase(), c: clsOf(t), k, a: addr(t), s: 0 };
    const ph = [t.phone, t['contact:phone'], t['contact:mobile'], t.mobile].flatMap(splitTel); if (ph.length) o.ph = [...new Set(ph)].join('; ');
    const put = (f, v) => { if (v) o[f] = String(v).slice(0, 300); }; put('hr', t.opening_hours); put('w', t.website || t['contact:website'] || t.url); put('em', t.email || t['contact:email']); put('lv', t['addr:floor'] || String(t.level ?? '').split(';').map(v => v.trim()).filter(v => /^-?\d+$/.test(v)).map(v => +v < 0 ? v : +v + 1).join(', ')); put('cd', t['check_date:opening_hours'] || t.check_date); put('br', t['brand:wikidata']); put('bn', nm({ name: t['branch:ru'] || t['branch:en'] || t.branch })); if (bid) o.bid = bid; o.g = catOf(k, o.q, o.c); M.p.push(o);
  };
  const poly = (id, t, rs) => {
    rs = rs.filter(r => r.length >= 6 && Math.abs(area(r)) > 1); if (!rs.length || !near(rs[0])) return;
    rs = orient(rs);
    const isPart = t['building:part'] && t['building:part'] !== 'no', isB = t.building && t.building !== 'no';
    if (isB || isPart) {
      if (t.location === 'underground' || num(t.layer) < 0) return;
      if (!inArea(...center(rs[0]), isB ? 0 : 30)) return;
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
    if (k >= 0) { M.g.push({ k, r: rs }); const n = nm(t); if (n) { const [x, y] = center(rs[0]); if (inArea(x, y)) M.p.push({ id, x, y, n, q: allNames(t), c: k === 3 ? 'w' : 'g', k: kindOf(t), s: Math.abs(area(rs[0])) }); } }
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
    const l = line(w); if (l.length < 4) continue; if (FENCE.test(t.barrier || '') && !t.highway && near(l)) M.f.push(l);
    const closed = w.nodes[0] === w.nodes[w.nodes.length - 1] && l.length >= 8;
    if (t.highway && !(closed && t.area === 'yes')) {
      const c = ROAD[t.highway]; if (!c || !near(l)) continue;
      const under = t.tunnel && t.tunnel !== 'no', arch = t.tunnel === 'building_passage' || /^(yes|arcade)$/.test(t.covered || ''), shut = t.foot === 'no' || (/^(private|no)$/.test(t.access || '') && !/^(yes|designated|permissive|destination)$/.test(t.foot || ''));
      const fl = under && c[1] < 3 && !arch ? 't' : shut ? 'x' : arch || (under && c[1] > 2) ? 'p' : t.footway === 'crossing' || t.highway === 'crossing' ? 'z' : '';
      const lanes = num(t.lanes);
      M.r.push({ p: l, w: num(t.width) && num(t.width) < 40 ? num(t.width) : lanes && c[1] < 3 ? Math.max(c[0] * .6, lanes * 3.2) : c[0], c: c[1], n: c[1] < 5 && !(under && c[1] > 3) ? nm(t) : '', q: allNames(t), ...(fl && { f: fl }), ...(under && c[1] > 3 && { h: 1 }) });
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
  // Для пешей навигации: ворота и калитки, переходы, входы в здания
  for (const n of nodes.values()) { const t = n.t; if (!t || !inArea(n.x, n.y)) continue; const dr = doorOf(t, n.x, n.y); if (dr) M.d.push(dr); if (/^(gate|swing_gate|wicket_gate|door|turnstile|lift_gate|sliding_gate|entrance|kissing_gate|full-height_turnstile|chain)$/.test(t.barrier || '')) M.n.push([n.x, n.y, t.foot === 'no' || (!/lift_gate|chain/.test(t.barrier) && !/^(yes|designated|permissive)$/.test(t.foot || '') && (/^(private|no)$/.test(t.access || '') || t.locked === 'yes')) ? 0 : 1]); if (t.highway === 'crossing' && t.crossing !== 'no') M.x.push([n.x, n.y]); if (t.entrance && t.entrance !== 'no' && !/^(emergency|exit|service|garage)$/.test(t.entrance)) M.e.push([n.x, n.y]); }
  // Филиалам без телефона подходит общий номер сети, если он повторяется у нескольких филиалов
  const nets = new Map(); for (const p of M.p) if (p.br) { let g = nets.get(p.br); if (!g) nets.set(p.br, g = { t: new Map(), w: '' }); for (const x of splitTel(p.ph)) { const k = x.replace(/\D/g, ''); const e = g.t.get(k) || [x, 0]; e[1]++; g.t.set(k, e); } if (p.w && !g.w) g.w = p.w; }
  for (const p of M.p) if (p.br) { const g = nets.get(p.br); if (!p.ph) { const e = [...g.t.values()].sort((a, b) => b[1] - a[1])[0]; if (e && e[1] > 1) { p.ph = e[0]; p.net = 1; } } if (!p.w && g.w) p.w = g.w; }
  // Подписи улиц: точки вдоль линий не чаще чем через 200 м
  const by = new Map();
  for (const r of M.r) if (r.n && r.c < 5) { let g = by.get(r.n); if (!g) by.set(r.n, g = { n: r.n, q: r.q, c: r.c, l: [] }); g.c = Math.min(g.c, r.c); 
    for (let i = 2; i < r.p.length; i += 2) { const ax = r.p[i - 2], ay = r.p[i - 1], bx = r.p[i], by_ = r.p[i + 1], L = Math.hypot(bx - ax, by_ - ay); if (L < 12) continue; const x = (ax + bx) / 2, y = (ay + by_) / 2;
      if (!inArea(x, y, -15) || g.l.some(s => Math.hypot(s[0] - x, s[1] - y) < 200)) continue; g.l.push([x, y, (bx - ax) / L, (by_ - ay) / L]); } }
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
const QUERY = `[out:json][timeout:90][bbox:${BOX.join(',')}];(way[building];rel[building];way["building:part"];rel["building:part"];way[highway];way[railway=rail];way[waterway];way[natural];rel[natural];way[leisure];rel[leisure];way[landuse];rel[landuse];way[place=square];way[amenity~"^(parking|fountain)$"];nwr[name][amenity];nwr[name][shop];nwr[name][tourism];nwr[name][historic];nwr[name][office];nwr[name][craft];nwr[name][healthcare];nwr[name][leisure];node[name][railway=station];way[barrier~"^(fence|wall|retaining_wall|city_wall|hedge|guard_rail|jersey_barrier|cable_barrier|yes)$"];node[barrier];node[highway=crossing];node[entrance];nwr[!name][amenity~"^(kindergarten|school|clinic|hospital|doctors|dentist|pharmacy|bank|atm|police|post_office|fuel)$"];);out body qt;>;out skel qt;`;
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
      if (d.elements && !d.remark && d.elements.filter(e => e.type === 'way').length > 3000) el = d.elements;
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

const DOORQ = (() => { const b = BOX.join(','); return `[out:json][timeout:60];(node[entrance](${b});node[barrier~"^(gate|swing_gate|sliding_gate|wicket_gate|lift_gate)$"](${b}););out body qt;`; })();
async function loadDoors() {
  if (S.map.d) return;
  const saved = await DB.get('doors').catch(() => null); if (saved) { S.doors = saved; relabel(); return; }
  if (!navigator.onLine) return;
  for (const u of [SERVERS[2], SERVERS[0], SERVERS[1]]) {
    try {
      const d = await getJSON(u, { method: 'POST', headers: { 'Content-Type': 'application/x-www-form-urlencoded' }, body: 'data=' + encodeURIComponent(DOORQ) }, 45000);
      if (!d.elements || d.remark || d.elements.length < 30) continue;
      const l = []; for (const e of d.elements) { if (!e.tags) continue; const [x, y] = toXY(e.lat, e.lon); if (!inArea(x, y)) continue; const q = doorOf(e.tags, x, y); if (q) l.push(q); }
      S.doors = l; relabel(); await DB.set('doors', l); toast('Подъезды и въезды добавлены на карту'); return;
    } catch (e) { }
  }
}

/* ───────── 5. База данных на телефоне ───────── */
const DB = {
  d: null,
  open() { return new Promise((ok, no) => { const q = indexedDB.open('kentron3d', 1); q.onupgradeneeded = () => { const d = q.result; d.createObjectStore('kv'); d.createObjectStore('objs', { keyPath: 'id' }); d.createObjectStore('photos', { keyPath: 'id' }).createIndex('obj', 'obj'); }; q.onsuccess = () => { this.d = q.result; this.d.onclose = () => { this.d = null; }; ok(); }; q.onerror = () => no(q.error); }); },
  async run(store, mode, f) { if (!this.d) await this.open(); return new Promise((ok, no) => { const t = this.d.transaction(store, mode), q = f(t.objectStore(store)); t.oncomplete = () => ok(q && q.result); t.onerror = t.onabort = () => no(t.error || new Error('Не удалось записать')); }); },
  get(k) { return this.run('kv', 'readonly', s => s.get(k)); },
  set(k, v) { return this.run('kv', 'readwrite', s => s.put(v, k)); },
};
/* Шифрование. Данные закрыты случайным ключом MK (AES-GCM, 256 бит). Сам MK лежит в базе только в обёртках: под PIN-кодом, под запасным кодом и под Face ID. */
const CR = window.crypto && crypto.subtle, te = new TextEncoder(), td = new TextDecoder(), rnd = n => crypto.getRandomValues(new Uint8Array(n));
let LOCK = null, MK = null;
const seal = async (k, buf, ad) => { const iv = rnd(12); return { iv, ct: await CR.encrypt({ name: 'AES-GCM', iv, additionalData: te.encode(ad) }, k, buf) }; }, unseal = (k, e, ad) => CR.decrypt({ name: 'AES-GCM', iv: e.iv, additionalData: te.encode(ad) }, k, e.ct);
const passKey = async (p, salt, iterations) => CR.deriveKey({ name: 'PBKDF2', hash: 'SHA-256', salt, iterations }, await CR.importKey('raw', te.encode(p), 'PBKDF2', false, ['deriveKey']), { name: 'AES-GCM', length: 256 }, false, ['encrypt', 'decrypt']);
const bioKey = async b => CR.deriveKey({ name: 'HKDF', hash: 'SHA-256', salt: new Uint8Array(), info: te.encode('kentron3d') }, await CR.importKey('raw', b, 'HKDF', false, ['deriveKey']), { name: 'AES-GCM', length: 256 }, false, ['encrypt', 'decrypt']);
const mainKey = raw => CR.importKey('raw', raw, 'AES-GCM', false, ['encrypt', 'decrypt']);
const secret = () => { if (!LOCK || LOCK.off) return null; if (!MK) throw new Error('Приложение заблокировано'); return MK; };
const putObj = async o => { const k = secret(), r = plain(o), v = k ? { id: r.id, e: await seal(k, te.encode(JSON.stringify(r)), 'obj:' + r.id) } : r; return DB.run('objs', 'readwrite', s => s.put(v)); };
const readObj = async r => r.e ? JSON.parse(td.decode(await unseal(MK, r.e, 'obj:' + r.id))) : r;
const putPhoto = async p => { const k = secret(), v = k ? { id: p.id, obj: p.obj, e: await seal(k, p.b, 'photo:' + p.id) } : { id: p.id, obj: p.obj, b: p.b }; return DB.run('photos', 'readwrite', s => s.put(v)); };
const readPhoto = async r => r.e ? { id: r.id, obj: r.obj, b: await unseal(MK, r.e, 'photo:' + r.id) } : r;
const setS = async (k, v) => { const m = secret(); return DB.set(k, m ? { e: await seal(m, te.encode(JSON.stringify(v)), 'kv:' + k) } : v); }, getS = async k => { const v = await DB.get(k); return v && v.e ? JSON.parse(td.decode(await unseal(MK, v.e, 'kv:' + k))) : v; };
const S = { map: null, objs: [], types: [], floors: {}, lv: {}, bld: {}, wait: [], cat: '', cf: {}, set: { theme: 'auto', shadow: true, labels: true, poi: true, mine: true, vis: true }, only: new Set(), tags: new Set(), photo: false, contact: false };
const saveSet = () => DB.set('settings', S.set).catch(() => { });

/* ───────── 6. Отрисовка WebGL ───────── */
const $ = s => document.querySelector(s), glc = $('#gl'), ovc = $('#ov'), ctx = ovc.getContext('2d');
let gl, P1, P2, W = 1, H = 1, DPR = 1, dark = false, dirty = true;
const hex = h => [parseInt(h.slice(1, 3), 16) / 255, parseInt(h.slice(3, 5), 16) / 255, parseInt(h.slice(5, 7), 16) / 255];
// 0 земля 1 парк 2 лес 3 площадка 4 вода 5 площадь 6 кайма дорог 7 улица 8 главная 9 дорожка 10 рельсы 11.. туф 17 общественные 18 храмы 19 за границей участка 20 граница
const PAL_L = ['#efe6dc', '#c9dcae', '#b4cf9a', '#a9cfa4', '#8fc3dd', '#f7f0e6', '#d8c7b8', '#ffffff', '#ffe2a6', '#fbf7f1', '#a89a92', '#eab8a0', '#e3a892', '#efc9ae', '#dfb3a6', '#f0d3bd', '#e8c0b0', '#d99a83', '#c98a78', '#dfd5cb', '#b9a496'].map(hex);
const PAL_D = ['#1b171d', '#23332a', '#1f3027', '#2a4136', '#1c3b52', '#2a242b', '#120f14', '#3b333c', '#6a4d3a', '#2f2930', '#4c4249', '#6b4a47', '#5f4243', '#75544c', '#5d4549', '#785c54', '#69504e', '#8a5a4c', '#94604f', '#110e13', '#51444c'].map(hex);
const PF_L = new Float32Array(PAL_L.flat()), PF_D = new Float32Array(PAL_D.flat());
const SKY_L = hex('#dfe9ee'), SKY_D = hex('#0f0c14');
const SUN = (() => { const v = [-.45, -.62, .75], l = Math.hypot(...v); return v.map(a => a / l); })();
const GV = `#version 300 es
precision highp float;precision highp int;in vec2 aP;in vec2 aN;in vec4 aC;in float aM;uniform mat4 uVP;uniform float uPx;uniform vec3 uPal[21];uniform int uMode;out vec4 vC;out vec2 vP;
void main(){vec4 c=uVP*vec4(aP,0.,1.);float L=length(aN);vec2 p=aP;if(L>0.)p+=aN*max(1.,aM*uPx*c.w/L);vC=uMode==1?aC:vec4(uPal[int(aC.r*255.+.5)],aC.a);vP=p;gl_Position=uVP*vec4(p,0.,1.);}`;
const GF = `#version 300 es
precision highp float;precision highp int;in vec4 vC;in vec2 vP;uniform vec3 uSky,uEye;uniform vec2 uFog;uniform float uA;out vec4 o;void main(){o=vec4(mix(vC.rgb,uSky,smoothstep(uFog.x,uFog.y,distance(uEye,vec3(vP,0.)))),vC.a*uA);}`;
const BV = `#version 300 es
precision highp float;precision highp int;in vec4 aP;in vec4 aC;in vec3 aN;uniform mat4 uVP;uniform vec3 uPal[21];uniform int uMode;uniform vec3 uSun;uniform vec4 uHi;out vec3 vC,vN,vW;out float vU,vF,vR;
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
const heightOf = b => S.floors[b.id] ? S.floors[b.id] * FLOOR + 1 : b.e && b.mf ? Math.max(b.h, b.mf * FLOOR + 1) : b.h;   // mf — самый высокий этаж, где есть организация
const floorsOf = b => S.floors[b.id] || b.l || Math.max(1, Math.round((heightOf(b) - 1) / FLOOR)), floorH = b => clamp((heightOf(b) - (b.rh || 0) - .7) / floorsOf(b), 2.2, 7);
const flo = v => { const s = String(v ?? ''), m = s.match(/-?\d+/); return m ? clamp(+m[0], -5, 60) || 1 : /цок|подв/i.test(s) ? -1 : null; };
/* Точка на фасаде: ближайшая стена к (x, y), высота по этажу */
function facade(b, x, y, f) {
  let e = null; for (const r of b.r) for (let i = 0, n = r.length; i < n; i += 2) { const j = (i + 2) % n, vx = r[j] - r[i], vy = r[j + 1] - r[i + 1], L = Math.hypot(vx, vy); if (L < .3) continue; const g = Math.min(.5, 1.2 / L), k = clamp(((x - r[i]) * vx + (y - r[i + 1]) * vy) / (L * L), g, 1 - g), px = r[i] + vx * k, py = r[i + 1] + vy * k, d = Math.hypot(x - px, y - py); if (!e || d < e.d) e = { d, x: px + vy / L * .5, y: py - vx / L * .5, nx: vy / L, ny: -vx / L }; }
  if (!e) return null; e.z = f < 0 ? .2 : clamp(((f || 1) - .5) * floorH(b), 1, Math.max(1, heightOf(b) - .5)); return e;
}
function seat(p) {                                                   // место организации из OSM: этаж указал пользователь, либо он есть в данных
  const b = p.b; p.fl = S.lv[p.id] ?? flo(p.lv); p.px = p.x; p.py = p.y; p.face = null; if (p.o) { p.z = b ? heightOf(b) : 0; return; } if (!b) { p.z = 0; return; } if (p.bid && p.fl == null) { p.z = heightOf(b); return; }
  const e = facade(b, p.x, p.y, p.fl); if (e) { p.px = e.x; p.py = e.y; p.z = e.z; p.face = e; } else p.z = heightOf(b);
}
function reseat(b) {                                                 // этажи в доме изменились: высота, иконки, обзор камер
  const h = heightOf(b); b.mf = Math.max(0, ...(S.inB.get(b) || []).map(p => S.lv[p.id] ?? flo(p.lv) ?? 0), ...S.objs.filter(o => isO(o) && o.b === b).map(o => flo(o.floor) || 0)); for (const p of S.inB.get(b) || []) seat(p); for (const o of S.objs) if (o.b === b) place(o);
  if (heightOf(b) !== h && !b.hid) { FV++; const k = cellKey(b); if (CELLS.has(k)) buildCell(k); } relabel();
}
/* Закрыта ли точка домами, если смотреть из камеры */
function hidden(x, y, z) {
  const [ex, ey, ez] = V.e, L = Math.hypot(ex - x, ey - y); if (L < 1) return false; const dx = (ex - x) / L, dy = (ey - y) / L, dz = (ez - z) / L, T = Math.min(L, dz > .001 ? (S.maxH - z) / dz : L, 700), seen = new Set(); if (T <= 0) return false;
  for (let t = 0, kx = null, ky = null; ; t = Math.min(T, t + CELL / 3)) {
    const cx = Math.floor((x + dx * t) / CELL), cy = Math.floor((y + dy * t) / CELL); if (cx !== kx || cy !== ky) { kx = cx; ky = cy; for (const i of GRID.get(cx + ':' + cy) || []) { if (seen.has(i)) continue; seen.add(i); const b = S.map.b[i]; if (b.hid) continue; const h = heightOf(b); if (h < z) continue;
      for (const r of b.r) for (let a = 0, n = r.length; a < n; a += 2) { const c = (a + 2) % n, vx = r[c] - r[a], vy = r[c + 1] - r[a + 1], q = dx * vy - dy * vx; if (Math.abs(q) < 1e-9) continue; const wx = r[a] - x, wy = r[a + 1] - y, d = (wx * vy - wy * vx) / q, k = (wx * dy - wy * dx) / q; if (d > .05 && d < T && k >= 0 && k < 1) { const u = z + dz * d; if (u < h && u >= (b.m || 0)) return true; } } } }
    if (t >= T) return false;
  }
}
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
  const box = (a, b, c, d, k) => { const n = m.n; for (const [u, v] of [[a, b], [c, b], [c, d], [a, d]]) m.g(...fromArea(u, v), 0, 0, ...pc(k), 0); m.i.push(n, n + 1, n + 2, n, n + 2, n + 3); }, { hw, hh } = AREA; box(-hw, -hh, hw, hh, 0);
  for (const k of [0, 1, 2, 4, 3]) for (const g of S.map.g) if (g.k === k) addPoly(m, g.r, pc([1, 2, 3, 4, 5][k]));
  const R = S.map.r.filter(r => !r.h);
  for (const r of R) if (r.c === 7) addLine(m, r.p, r.w / 2, pc(4), 1, true);
  for (const r of R) if (r.c === 5) addLine(m, r.p, r.w / 2, pc(9), .35, false);
  for (const r of R) if (r.c < 5 && r.c !== 3) addLine(m, r.p, r.w / 2 + .7, pc(6), r.c < 2 ? 1.6 : r.c === 2 ? 1 : .5, r.c < 3);
  for (const c of [4, 3, 2, 1, 0]) for (const r of R) if (r.c === c) addLine(m, r.p, r.w / 2, pc(c === 0 ? 8 : c === 3 ? 5 : 7), c < 2 ? 1 : c === 2 ? .55 : .3, true);
  for (const r of R) if (r.c === 6) addLine(m, r.p, .8, pc(10), .6, false);
  for (const f of S.map.f || []) addLine(m, f, .16, pc(10), .45, false);
  box(-Q, -Q, -hw, Q, 19); box(hw, -Q, Q, Q, 19); box(-hw, -Q, hw, -hh, 19); box(-hw, hh, hw, Q, 19); addLine(m, [[-hw, -hh], [hw, -hh], [hw, hh], [-hw, hh]].flatMap(p => fromArea(...p)), 1, pc(20), 1.2, true, true);   // всё за границей участка закрыто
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
  if (!o.pts && o.xy && blocks(o)) { const r = (o.wide || 6) / 2, c2 = []; for (let i = 0; i < 24; i++) c2.push(o.xy[0] + Math.cos(i * Math.PI / 12) * r, o.xy[1] + Math.sin(i * Math.PI / 12) * r); addPoly(m, [c2], rgb('#b3261e', sel ? .45 : .28)); addLine(m, c2, .2, rgb('#b3261e', .9), 1, false, true); }
  if (o.type === 'camera' && o.xy) { const r = sectorRing(o); if (o.fov >= 355) r.splice(0, 2); if (S.set.vis === false || !GRID) addPoly(m, orient([r]), rgb(c, sel ? .42 : .24));
    else { addPoly(m, orient([r]), rgb(c, sel ? .12 : .06)); const k = rgb(c, sel ? .42 : .26); for (const q of camVis(o).quads) { const i = m.g(q[0], q[1], 0, 0, ...k, 0); m.g(q[2], q[3], 0, 0, ...k, 0); m.g(q[4], q[5], 0, 0, ...k, 0); m.g(q[6], q[7], 0, 0, ...k, 0); m.i.push(i, i + 1, i + 2, i, i + 2, i + 3); } }
    addLine(m, r, .35, rgb(c, sel ? .9 : .6), sel ? 1.3 : .8, false, true); }
}
function buildShapes() {
  if (!gl || !S.map) return; let m = new Mesh();
  for (const o of visible()) if (UI.sel !== o.id && (!UI.draft || UI.draft.id !== o.id)) addShape(m, o, false);
  DB2 = upload(m, true, DB2); m = new Mesh(); const so = UI.sel && !(UI.draft && UI.draft.id === UI.sel) && byId(UI.sel); if (so) addShape(m, so, true);
  if (UI.draft) addShape(m, UI.draft, true); if (UI.route) { addLine(m, UI.route.pts, 1.7, rgb('#ffffff', .95), 4.6, true); addLine(m, UI.route.pts, 1.2, rgb('#1d5fbf', 1), 3.2, true); }
  if (UI.nav && UI.nav.r) { addLine(m, UI.nav.r.pts, 1.7, rgb('#ffffff', .95), 5, true); addLine(m, UI.nav.r.pts, 1.2, rgb('#1d5fbf', 1), 3.6, true); } if (S.cat) addLine(m, [[-1, -1], [1, -1], [1, 1], [-1, 1]].flatMap(([a, b]) => fromRect(ZONE, a * ZONE.hw, b * ZONE.hh)), .8, rgb('#a3243b', .7), 1.4, true, true);
  if (UI.draw && UI.draw.pts.length) { const p = UI.draw.pts, c = UI.draw.color; if (UI.draw.geom === 'poly' && p.length >= 6) addPoly(m, orient([p]), rgb(c, .28)); if (p.length >= 4) addLine(m, p, .8, rgb(c, 1), 1.8, true, UI.draw.geom === 'poly' && p.length >= 6); for (let i = 0; i < p.length; i += 2) addLine(m, [p[i], p[i + 1], p[i] + .1, p[i + 1]], 1, rgb(c, 1), 4.5, true); }
  DR = upload(m, true, DR); relabel();
}
let HB = null, HF = null;                                          // выделенный дом и этаж
function highlight(b, f) { HB = b || null; HF = f ?? null; if (HI) { gl.deleteVertexArray(HI.va); gl.deleteBuffer(HI.vb); gl.deleteBuffer(HI.ib); HI = null; } if (b) { const m = new Mesh(); for (const p of b.hid ? S.map.b.filter(p => p.of === b.id) : [b]) addBuilding(m, p); HI = upload(m, false); } dirty = true; }
function initGL() {
  gl = glc.getContext('webgl2', { antialias: true, stencil: true, alpha: false, powerPreference: 'high-performance' }); if (!gl) return false;
  P1 = prog(GV, GF, ['aP', 'aN', 'aC', 'aM']); P2 = prog(BV, BF, ['aP', 'aC', 'aN']); GB = DB2 = DR = HI = null; CH = []; CELLS = new Map(); gl.blendFunc(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA); return true;
}
glc.addEventListener('webglcontextlost', e => { e.preventDefault(); gl = null; });
glc.addEventListener('webglcontextrestored', () => { if (initGL() && S.map) { buildGround(); buildCity(); buildShapes(); } });

/* ───────── 7. Камера и жесты ───────── */
const FOV = 36 * Math.PI / 180, TAN = Math.tan(FOV / 2), MAXP = 1.22;
const C = { x: ZONE.x, y: ZONE.y, d: 1500, b: ZONE.b, p: .9 };
let V = null;
const mul = (a, b) => { const o = new Float32Array(16); for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) { let s = 0; for (let k = 0; k < 4; k++) s += a[k * 4 + j] * b[i * 4 + k]; o[i * 4 + j] = s; } return o; };
function setCam() {
  { const [u, v] = toArea(C.x, C.y); if (Math.abs(u) > AREA.hw || Math.abs(v) > AREA.hh) [C.x, C.y] = fromArea(clamp(u, -AREA.hw, AREA.hw), clamp(v, -AREA.hh, AREA.hh)); } C.d = clamp(C.d, 60, 8000); C.p = clamp(C.p, 0, MAXP);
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
  else if (pts.size === 2) G = { two: true, m0: mid(), m: mid(), mode: '', moved: true, tw: false }; if (UI.nav) navFree();
});
glc.addEventListener('pointermove', e => {
  const p = pts.get(e.pointerId); if (!p || !G) return; const ox = p.x, oy = p.y; p.x = e.clientX; p.y = e.clientY;
  if (pts.size === 1 && !G.two) {
    if (!G.moved && Math.hypot(p.x - G.sx, p.y - G.sy) < 8) return; if (!G.moved) { G.moved = true; clearTimeout(longT); if (UI.nav) navFree(); }
    if (G.rot) { C.b += (p.x - ox) * .006; C.p -= (p.y - oy) * .005; } else { const t = performance.now(), d = dragTo(G.x, G.y, p.x, p.y), dt = Math.max(8, t - (G.lt || t - 16)); vel = [d[0] / dt, d[1] / dt, t]; G.lt = t; }
    G.x = p.x; G.y = p.y; setCam();
  } else if (pts.size === 2 && G.two) {
    const m = mid(), o = G.m; if (!G.mode) { const dd = Math.abs(m.d - G.m0.d), my = m.y - G.m0.y; if (dd > 14 || Math.abs(m.a - G.m0.a) > .12 || Math.hypot(m.x - G.m0.x, my) > 34) G.mode = 'zoom'; else return; G.m = m; return; }     // наклон пальцами отключён намеренно: вид меняет только кнопка 2D/3D
    {
      const g = groundAt(o.x, o.y, 6); let da = m.a - o.a; if (da > Math.PI) da -= 2 * Math.PI; if (da < -Math.PI) da += 2 * Math.PI; G.ra = (G.ra || 0) + da;
      if (Math.abs(G.ra) > .5) G.tw = true; C.d = clamp(C.d * o.d / Math.max(20, m.d), 60, 8000); if (G.tw) C.b -= da; setCam();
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
  gl.disable(gl.DEPTH_TEST); gl.disable(gl.CULL_FACE); gl.disable(gl.STENCIL_TEST); gl.enable(gl.BLEND); flat(GB, 0, 1); const mine_ = C.d < NEAR * 1.6 || filtering(); if (mine_) flat(DB2, 1, 1);
  const m = V.m, vis = CH.filter(c => { const [a, b, z, x, y] = c.a; const o = [0, 0, 0, 0, 0]; for (let i = 0; i < 8; i++) { const X = i & 1 ? x : a, Y = i & 2 ? y : b, Z = i & 4 ? z : 0, w = m[3] * X + m[7] * Y + m[11] * Z + m[15], px = m[0] * X + m[4] * Y + m[8] * Z + m[12], py = m[1] * X + m[5] * Y + m[9] * Z + m[13]; if (px < -w) o[0]++; if (px > w) o[1]++; if (py < -w) o[2]++; if (py > w) o[3]++; if (w < 0) o[4]++; } return !o.includes(8) && Math.hypot(Math.max(a - V.e[0], 0, V.e[0] - x), Math.max(b - V.e[1], 0, V.e[1] - y)) < fog[1]; });
  use(P2); gl.uniform3fv(P2.u.uSun, SUN); gl.uniform1f(P2.u.uDark, dark ? 1 : 0);
  if (S.set.shadow && C.d < 1900) { gl.uniform1i(P2.u.uMode, 1); gl.enable(gl.STENCIL_TEST); gl.stencilFunc(gl.EQUAL, 0, 255); gl.stencilOp(gl.KEEP, gl.KEEP, gl.INCR); for (const c of vis) draw(c.g); gl.disable(gl.STENCIL_TEST); }
  gl.disable(gl.BLEND); gl.enable(gl.DEPTH_TEST); gl.enable(gl.CULL_FACE); gl.uniform1i(P2.u.uMode, 0); for (const c of vis) draw(c.g);
  if (HI) { gl.uniform1i(P2.u.uMode, 2); gl.uniform4fv(P2.u.uHi, dark ? [.95, .5, .5, 1] : [.78, .22, .3, 1]); draw(HI); }
  gl.disable(gl.DEPTH_TEST); gl.disable(gl.CULL_FACE); gl.enable(gl.BLEND); if (mine_) flat(DB2, 1, C.p < .5 ? .75 : .3); flat(DR, 1, 1); gl.bindVertexArray(null);
}

/* ───────── 8. Подписи и метки поверх карты ───────── */
const IC = {
  org: 'M4 21V5l9-2v18M13 9h7v12M3 21h18M7 8h2M7 12h2M7 16h2M16.500 13h.5M16.500 17h.5', camera: 'M4 8.500l12-4 2.200 6.500-12 4zM18 7.500l3 1M9 14l-1 4H3M3 15v6', note: 'M5 3h14v12l-5 6H5zM14 21v-6h5M8.500 8h7M8.500 12h4', event: 'M4 5h16v16H4zM4 10h16M8 3v4M16 3v4M9 15.500l2 2 4-4',
  door: 'M6 21V3h12v18M3 21h18M14 12h.5', gate: 'M4 21V5M4 9h17v4H4M9 9v4M14 9v4M2 21h5', parking: 'M9 20V4h5a4.500 4.500 0 010 9H9', zone: 'M5 6l9-2 6 7-4 9-11-2z', route: 'M8 19h7a4 4 0 000-8H9a4 4 0 010-8h7M5 19h.5M19 3h.5',
  star: 'M12 3l2.700 5.800 6.300.8-4.600 4.400 1.200 6.300-5.600-3.100-5.600 3.100 1.200-6.300L3 9.600l6.300-.8z', flag: 'M6 21V4h13l-3 4 3 4H6', key: 'M8 11a4 4 0 100 8 4 4 0 000-8zM11 12l8-8M16 7l3 3', alert: 'M12 4l9 16H3zM12 10v4M12 17v.2', home: 'M4 11l8-7 8 7v9h-5v-6H9v6H4z', car: 'M4 17v-5l2-5h12l2 5v5zM6 17v2M18 17v2M7.500 13.500h.5M16 13.500h.5M4.500 11h15', tree: 'M12 21v-7M12 3l6 11H6z', box: 'M4 8l8-4 8 4v8l-8 4-8-4zM4 8l8 4 8-4M12 12v8', bolt: 'M13 3L5 14h6l-1 7 8-11h-6z', wifi: 'M3 10a13 13 0 0118 0M6.500 13.500a8 8 0 0111 0M12 18v.2',
  med: 'M9 4h6v5h5v6h-5v5H9v-5H4V9h5z', pill: 'M5 13l8-8a4.200 4.200 0 016 6l-8 8a4.200 4.200 0 01-6-6zM9 9l6 6', kid: 'M12 3a3 3 0 100 6 3 3 0 000-6zM5 21l3-9h8l3 9zM12 12v5', cap: 'M2 9l10-5 10 5-10 5zM6 11.500V16c3 3 9 3 12 0v-4.500M22 9v6', book: 'M12 6c-3-2-6-2-9-1v14c3-1 6-1 9 1 3-2 6-2 9-1V5c-3-1-6-1-9 1zM12 6v14', bank: 'M3 9l9-5 9 5zM5 9v9M10 9v9M14 9v9M19 9v9M3 20h18', law: 'M12 4v16M7 20h10M5 7h14M5 7l-3 7h6zM19 7l-3 7h6z', food: 'M7 3v18M4 3v5a3 3 0 006 0V3M17 21V3c-3 2-3.500 7-2 10h2', bed: 'M3 19V6M3 16h18v3M21 16v-3a3 3 0 00-3-3h-8v6M6.500 10a1.500 1.500 0 100 3 1.500 1.500 0 000-3z', basket: 'M3 10h18l-2 10H5zM8 10l3-6M16 10l-3-6', bag: 'M5 8h14l1 13H4zM9 8V7a3 3 0 016 0v1', cut: 'M7.500 8L20 18M7.500 16L20 6M5.500 4a2.500 2.500 0 100 5 2.500 2.500 0 000-5zM5.500 15a2.500 2.500 0 100 5 2.500 2.500 0 000-5z', gym: 'M6 7v10M3 9.500v5M18 7v10M21 9.500v5M6 12h12', church: 'M12 2v7M9 5h6M5 21v-8l7-4 7 4v8zM12 21v-4', case: 'M4 8h16v12H4zM9 8V5h6v3M4 13h16',
  meet: 'M8 5a3 3 0 100 6 3 3 0 000-6zM16 5a3 3 0 100 6 3 3 0 000-6zM2 20c0-4 2-6 6-6 2 0 3 .5 4 1.500 1-1 2-1.500 4-1.500 4 0 6 2 6 6z', cal: 'M4 5h16v16H4zM4 10h16M8 3v4M16 3v4', lock: 'M5 11h14v10H5zM8 11V8a4 4 0 018 0v3M12 15v2', face: 'M4 8V4h4M16 4h4v4M20 16v4h-4M8 20H4v-4M9 9v1.500M15 9v1.500M12 9v4h-1M9 15.500c2 1.500 4 1.500 6 0', del: 'M9 5h12v14H9l-6-7zM12 9l6 6M18 9l-6 6',
  chat: 'M4 5h16v11H11l-5 4v-4H4zM8 9h8M8 12.500h5', edit: 'M4 20l1-4L16 5l3 3L8 19zM14 7l3 3',
  walk: 'M13 3a1.800 1.800 0 100 3.600 1.800 1.800 0 000-3.600zM9 21l2.500-6-2-3 1.500-4.500 3 1.500 1.500 2.500 3 1M11 8L7.500 10 7 13M11.500 15l3 2 1 4', fence: 'M4 21V8l2-3 2 3v13zM10 21V8l2-3 2 3v13zM16 21V8l2-3 2 3v13zM2 12h20M2 17h20', arch: 'M3 21V4h18v17M8 21v-7a4 4 0 018 0v7M3 21h5M16 21h5', drive: 'M4 4v16M20 4v16M12 20V7M7.500 11.500L12 7l4.500 4.500', turnl: 'M18 20v-7a4 4 0 00-4-4H5M9 5L5 9l4 4', turnr: 'M6 20v-7a4 4 0 014-4h9M15 5l4 4-4 4', up: 'M12 21V4M6 10l6-6 6 6',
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
const HAVE = '#0b8a47';                                              // организации, где у вас есть контакт
function haveRing(x, m, r) { x.beginPath(); x.arc(m, m, r + 3, 0, 7); x.lineWidth = 3.4; x.strokeStyle = HAVE; x.stroke(); }
function haveMark(x, cx, cy) { x.beginPath(); x.arc(cx, cy, 7.5, 0, 7); x.fillStyle = '#fff'; x.fill(); x.beginPath(); x.arc(cx, cy, 6.3, 0, 7); x.fillStyle = HAVE; x.fill(); x.fillStyle = '#fff'; x.beginPath(); x.arc(cx, cy - 1.9, 1.9, 0, 7); x.fill(); x.beginPath(); x.ellipse(cx, cy + 3.2, 3.4, 2.4, 0, Math.PI, 0); x.fill(); }
/* Значок организации. Бледный, с пунктиром — этаж не указан, показан на первом */
function catSprite(g, faint, big, men) { const k = CAT[g] || CAT.office, r = big ? 15 : 11.5, w = r * 2 + (men ? 20 : 6); return sprite('cat' + k.id + (faint ? 'f' : '') + (men ? 'm' : '') + r + dark, w, w, x => { const m = w / 2; x.save(); if (men) haveRing(x, m, r); x.beginPath(); x.arc(m, m, r, 0, 7); x.fillStyle = faint ? (dark ? 'rgba(46,38,44,.9)' : 'rgba(255,253,251,.92)') : k.c; x.fill(); x.lineWidth = 1.6; x.strokeStyle = faint ? k.c : '#fff'; if (faint) x.setLineDash([3, 2.4]); x.stroke(); x.setLineDash([]); const q = r / 17; x.translate(m - 12 * q, m - 12 * q); x.scale(q, q); x.strokeStyle = faint ? (dark ? '#d9c8c0' : k.c) : '#fff'; x.lineWidth = 2.3; x.lineCap = x.lineJoin = 'round'; x.stroke(new Path2D(IC[k.i])); x.restore(); if (men) haveMark(x, m + r * .8, m - r * .8); }); }
// Обычная иконка организации с точкой: к ней добавлены мои данные
function mySprite(o) {
  const own = o.type !== 'org', k = CAT[o.cg] || CAT.office, col = own ? colorOf(o) : k.c, icon = own ? typeOf(o).icon : k.i, faint = !!o.face && o.fl == null, r = 11.5, men = hasMen(o), w = men ? 43 : 30; return sprite('my' + col + icon + (faint ? 'f' : '') + (men ? 'm' : '') + dark, w, w, x => { const m = w / 2; x.save(); if (men) haveRing(x, m, r); x.beginPath(); x.arc(m, m, r, 0, 7); x.fillStyle = faint ? (dark ? 'rgba(46,38,44,.9)' : 'rgba(255,253,251,.92)') : col; x.fill(); x.lineWidth = 1.6; x.strokeStyle = faint ? col : '#fff'; if (faint) x.setLineDash([3, 2.4]); x.stroke(); x.setLineDash([]); const q = r / 17; x.translate(m - 12 * q, m - 12 * q); x.scale(q, q); x.strokeStyle = faint ? (dark ? '#d9c8c0' : col) : '#fff'; x.lineWidth = 2.3; x.lineCap = x.lineJoin = 'round'; x.stroke(new Path2D(IC[icon] || IC.pin)); x.restore(); if (men) return haveMark(x, m + r * .8, m - r * .8); x.beginPath(); x.arc(m + 9, m - 9, 4, 0, 7); x.fillStyle = '#1d5fbf'; x.fill(); x.lineWidth = 1.5; x.strokeStyle = '#fff'; x.stroke(); });
}
function countSprite(g, n, men) { const k = CAT[g] || CAT.office, w = 46; return sprite('cnt' + k.id + n + (men ? 'm' : '') + dark, w, w, x => { x.translate(3, 3); if (men) haveRing(x, 20, 17); x.beginPath(); x.arc(20, 20, 17, 0, 7); x.fillStyle = k.c; x.fill(); x.lineWidth = 2.4; x.strokeStyle = '#fff'; x.stroke(); x.fillStyle = '#fff'; x.font = '700 15px ' + FF; x.textAlign = 'center'; x.textBaseline = 'middle'; x.fillText(n, 20, 20.5); if (men) haveMark(x, 34, 6); }); }
function pinSprite(o, sel) { const c = colorOf(o), i = o.type === 'org' && CAT[o.cg] && o.cg !== 'office' ? CAT[o.cg].i : typeOf(o).icon, r = sel ? 21 : 16, men = hasMen(o), w = r * 2 + (men ? 20 : 8), faint = o.face && o.fl == null && o.type === 'org'; return sprite('pin' + c + i + r + (faint ? 'f' : '') + (men ? 'm' : ''), w, w, x => { x.save(); x.shadowColor = 'rgba(30,10,10,.35)'; x.shadowBlur = 4; x.shadowOffsetY = 1; x.fillStyle = '#fff'; x.beginPath(); x.arc(w / 2, w / 2, r, 0, 7); x.fill(); x.shadowColor = 'transparent'; if (men) haveRing(x, w / 2, r - 1); x.fillStyle = x.strokeStyle = c; x.beginPath(); x.arc(w / 2, w / 2, r - 2, 0, 7); if (faint) { x.lineWidth = 2; x.setLineDash([4, 3]); x.stroke(); x.setLineDash([]); } else x.fill(); const k = r / 18; x.translate(w / 2 - 12 * k, w / 2 - 12 * k); x.scale(k, k); x.strokeStyle = faint ? c : '#fff'; x.lineWidth = 2.2; x.lineCap = x.lineJoin = 'round'; x.stroke(new Path2D(IC[i] || IC.pin)); x.restore(); if (men) haveMark(x, w / 2 + r * .8, w / 2 - r * .8); }); }
const NEAR = 800;                                                      // ближе этого расстояния видны мои объекты и организации
const stem = (o, sel) => o.face ? 0 : sel ? 38 : 30;
const DOORZ = 420, isEntry = o => o.type === 'door' || o.type === 'gate' || o.type === 'bar';   // входы и въезды видны ближе этого расстояния
const DOORKINDS = ['Подъезд жилого дома', 'Вход в офисы', 'Другой вход'], DOORN = { s: 'Подъезд', m: 'Главный вход', e: 'Вход', g: 'Ворота во двор', l: 'Шлагбаум' };
const doorList = () => (S.map && (S.map.d || S.doors)) || [];
const doorTitle = (ek, num) => ek === DOORKINDS[0] ? (num ? 'Подъезд ' + num : '') : (ek === DOORKINDS[1] ? 'Вход в офисы' : 'Вход') + (num ? ' ' + num : '');
const doorNum = o => String(o.num || '').slice(0, 4);
function doorSprite(k, num, shut, mine) {
  const col = k === 'l' ? '#b3261e' : k === 'g' ? '#0b7685' : '#19794f', w = 26;
  return sprite('dr' + k + num + (shut ? 'x' : '') + (mine ? 'o' : '') + dark, w, w, x => {
    x.beginPath(); if (x.roundRect) x.roundRect(3, 3, 20, 20, k === 'g' || k === 'l' ? 10 : 5); else x.rect(3, 3, 20, 20); x.fillStyle = col; x.fill(); x.lineWidth = mine ? 2.6 : 1.6; x.strokeStyle = mine ? '#ffd24a' : '#fff'; x.stroke();
    if (num) { x.fillStyle = '#fff'; x.font = '700 ' + (num.length > 2 ? 9 : 12) + 'px ' + FF; x.textAlign = 'center'; x.textBaseline = 'middle'; x.fillText(num, 13, 13.5); }
    else { x.translate(6, 6); x.scale(14 / 24, 14 / 24); x.strokeStyle = '#fff'; x.lineWidth = 2.4; x.lineCap = x.lineJoin = 'round'; x.stroke(new Path2D(IC[k === 'l' ? 'gate' : k === 'g' ? 'drive' : 'door'])); }
    if (shut) { x.fillStyle = '#e8a21a'; x.beginPath(); x.arc(21, 5, 3.5, 0, 7); x.fill(); }
  });
}                   // то, что стоит на фасаде, рисуем ровно на своём этаже, без ножки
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
  const A = [], all_ = C.d < NEAR || filtering(); for (const o of mine) { if (!all_ && o !== UI.draft && UI.sel !== o.id && !(UI.route && o.type === 'meet' && o.date === UI.route.d)) continue; if (isEntry(o) && o !== UI.draft && UI.sel !== o.id && !filtering()) continue; const p = project(...o.at); if (p && p[2] < 9000 && p[0] > -60 && p[0] < W + 60 && p[1] > -60 && p[1] < H + 90) A.push([o, p, o === UI.draft || UI.sel === o.id]); }
  A.sort((a, b) => b[2] - a[2] || a[1][2] - b[1][2]);
  for (const [o, p, sel] of A) { const y = p[1] - stem(o, sel); if (sel) boxes.push([p[0] - 22, y - 22, p[0] + 22, y + 22]); const sm = !sel && isO(o) && !filtering(), pin = sel || free(p[0], y, sm ? 24 : 30, sm ? 24 : 30), it = { o, sel, pin, sm, t: null }; PINS.push(it); if (pin) T.push([it, p, y]); }
  for (const [it, p, y] of T) { const { o, sel, sm } = it; if (sm) { if (o.title && C.d < 700 && !(o.b && o.b === HB && C.p > .3)) { const h = hasMen(o), wt = h ? 700 : 500, m = measure(o.title, 12, wt); if (free(p[0], y + (h ? 19 : 14) + m.h / 2, m.w, m.h)) it.t = [o.title, 12, wt, h ? (dark ? '#7fd3a4' : '#0b6b38') : dark ? '#e6d8d2' : '#43302b']; } continue; } if (o.title && (sel || C.d < 1400) && !(o.face && o.b === HB && C.p > .3)) { const c = dark ? '#fff' : '#261b18', m = measure(o.title, 13, 700); if (sel || free(p[0], y - 20 - m.h / 2, m.w, m.h)) it.t = [o.title, 13, 700, c]; } }
  if (!S.set.labels) return;
  const ink = dark ? '#efe2dc' : '#3a2a26', L = [[6500, 13], [3600, 13], [1700, 12], [1700, 12], [600, 12]], on = q => q && q[0] > 0 && q[0] < W && q[1] > 0 && q[1] < H;
  const add = (t, size, weight, col, x, y, z, oy, more) => { const q = project(x, y, z); if (!on(q)) return false; const m = measure(t, size, weight); if (!free(q[0], q[1] + (oy === 'dot' ? m.h / 2 + 3 : oy), m.w, m.h + (oy === 'dot' ? 8 : 0))) return false; LAB.push({ t, size, weight, col, x, y, z, oy, ...more }); return true; };
  for (const p of S.big) { const d = far(p.x, p.y); if (d > (p.c === 'm' ? 3500 : 1500 + Math.sqrt(p.s) * 12)) continue; add(p.n, 13, 600, p.c === 'm' ? (dark ? '#ff9a9e' : '#a3243b') : p.c === 'w' ? (dark ? '#8fc9ec' : '#25678c') : (dark ? '#a9d3a2' : '#3c6b35'), p.x, p.y, 0, 0, { p }); }
  let n = 0; for (const b of S.map.lm) { const d = far(b.c[0], b.c[1]); if (d > (b.sp ? 2300 : 1100)) continue; if (add(b.n, 13, 700, ink, b.c[0], b.c[1], heightOf(b), -6) && ++n > 24) break; }
  n = 0; for (const g of S.streetsByRank) { if (n > 45) break; const [lim, size] = L[g.c]; for (const l of g.l) {
    const d = far(l[0], l[1]); if (d > lim) continue; const a = project(l[0], l[1], 0); if (!on(a)) continue; const k = d * .02, b = project(l[0] + l[2] * k, l[1] + l[3] * k, 0); if (!b) continue; const an = Math.atan2(b[1] - a[1], b[0] - a[0]), cs = Math.abs(Math.cos(an)), sn = Math.abs(Math.sin(an)), m = measure(g.n, size, 600, true);
    if (!free(a[0], a[1], m.w * cs + m.h * sn, m.w * sn + m.h * cs)) continue; LAB.push({ st: l, k, t: g.n, size, x: l[0], y: l[1] }); if (++n > 45) break; } }
  if (C.d < DOORZ && !S.cat && !filtering() && !UI.draw) {
    const own = S.set.mine ? S.objs.filter(o => isEntry(o) && o.p && UI.sel !== o.id && !(UI.draft && UI.draft.id === o.id)) : [];
    const put = (x, y, z, k, num, shut, more) => { const q = project(x, y, z); if (!on(q) || (C.p > .25 && hidden(x, y, z))) return; if (!free(q[0], q[1], 19, 19)) return; LAB.push({ dr: k, num, shut, x, y, z, ...more }); };
    for (const o of own) put(o.at[0], o.at[1], o.face ? 2.2 : 1, o.type === 'bar' ? 'l' : o.type === 'gate' ? 'g' : 's', o.type === 'door' ? doorNum(o) : '', o.access === 'Закрыт', { o });
    for (const d of doorList()) if (Math.hypot(d[0] - C.x, d[1] - C.y) < 260 && !own.some(o => Math.hypot(o.xy[0] - d[0], o.xy[1] - d[1]) < 4)) put(d[0], d[1], 2, d[2], d[3].slice(0, 4), d[4], { d });
  }
  const near = (k, R, max, lim, f) => { const l = []; for (const e of binNear(C.x, C.y, R, k)) { const x = k ? e.c[0] : e.x, y = k ? e.c[1] : e.y, d = far(x, y); if (d < lim) l.push([e, d + (shown.has(e) ? -200 : 0)]); } l.sort((a, b) => a[1] - b[1]); let c = 0, tries = 0; for (const q of l) { if (c >= max || tries++ > 500) break; if (f(q[0])) { c++; next.add(q[0]); } } }, next = new Set();
  const poi = p => {
    if (p.own || p.dup) return false; if (p.o) return add(p.n, 12, 500, dark ? '#d8c3e6' : '#5a3d78', p.px, p.py, p.z || 0, 0, { p }); const q = project(p.px, p.py, p.z || 0); if (!on(q) || (p.face && C.p > .25 && hidden(p.px, p.py, p.z))) return false; if (!free(q[0], q[1], 23, 23)) return false;
    const m = measure(p.n, 12, 500), t = C.d < 700 && !(HB && p.b === HB && C.p > .3) && free(q[0], q[1] + 14 + m.h / 2, m.w, m.h); LAB.push({ ico: p.g || 'office', faint: !!p.face && p.fl == null, t: t ? p.n : '', size: 12, weight: 500, col: dark ? '#e6d8d2' : '#43302b', x: p.px, y: p.py, z: p.z || 0, p }); return true;
  };
  if (S.cat) {                                                       // ни одна иконка не прячется: ни за домом, ни под соседней. Близкие собираются в кружок с числом
    const gs = []; for (const e of catShown()) { const a = e.o ? e.o.at : [e.p.px, e.p.py, e.p.z || 0], q = project(...a); if (!q || q[0] < -20 || q[0] > W + 20 || q[1] < -20 || q[1] > H + 20) continue; const g = gs.find(g => Math.abs(g.q[0] - q[0]) < 29 && Math.abs(g.q[1] - q[1]) < 29); if (g) g.l.push(e); else gs.push({ q, a, l: [e] }); }
    for (const g of gs) boxes.push([g.q[0] - 15, g.q[1] - 15, g.q[0] + 15, g.q[1] + 15]);
    for (const g of gs) { const e = g.l[0], one = g.l.length < 2, hm = one && e.o && hasMen(e.o), m = measure(e.n, 12, hm ? 700 : 500), t = one && C.d < 1300 && free(g.q[0], g.q[1] + 17 + m.h / 2, m.w, m.h); LAB.push({ ico: S.cat, faint: one && (e.o ? !!e.o.face && e.o.fl == null : !!e.p.face && e.p.fl == null), big: true, cl: one ? null : g.l, t: t ? e.n : '', size: 12, weight: hm ? 700 : 500, col: hm ? (dark ? '#7fd3a4' : '#0b6b38') : dark ? '#e6d8d2' : '#43302b', x: g.a[0], y: g.a[1], z: g.a[2], p: e.p, o: e.o }); }
  }
  else if (S.set.poi && C.d < 800) near(0, Math.min(500, C.d * 1.1), 44, 700, p => poi(p));
  if (C.d < 600) near(1, Math.min(420, C.d), 40, 560, b => !(C.p > .25 && hidden(b.c[0], b.c[1], heightOf(b) + .2)) && add(b.u, 11, 600, dark ? '#cdb5ab' : '#7a4a3c', b.c[0], b.c[1], heightOf(b), 0));
  shown = next;
}
/* Этажи на фасаде выделенного дома: линии между этажами и номера на самой заметной стене */
function floorMarks(b, cur) {
  const n = floorsOf(b); if (C.p < .3 || n < 2) return; const fh = floorH(b), H1 = n * fh, r = b.r[0], es = [];
  for (let i = 0; i < r.length; i += 2) { const j = (i + 2) % r.length, vx = r[j] - r[i], vy = r[j + 1] - r[i + 1]; if (vy * (V.e[0] - r[i]) - vx * (V.e[1] - r[i + 1]) <= 0) continue; const p = project(r[i], r[i + 1], H1 / 2), q = project(r[j], r[j + 1], H1 / 2); if (p && q && Math.abs(p[0] - q[0]) > 18) es.push([Math.abs(p[0] - q[0]), r[i], r[i + 1], r[j], r[j + 1], vx, vy]); }
  es.sort((a, c) => c[0] - a[0]); const e = es.slice(0, 5).find(e => { const L = Math.hypot(e[5], e[6]); return !hidden((e[1] + e[3]) / 2 + e[6] / L * .5, (e[2] + e[4]) / 2 - e[5] / L * .5, H1 * .8); }) || es[0]; if (!e) return;
  const A = z => project(e[1], e[2], z), B = z => project(e[3], e[4], z), a0 = A(0), a1 = A(fh); if (!a0 || !a1) return; const st = Math.abs(a1[1] - a0[1]), k = st >= 12 ? 1 : st >= 6 ? 2 : 5; const lft = a0[0] < (B(0) || a0)[0];
  if (cur > 0 && cur <= n) { const p = [A((cur - 1) * fh), B((cur - 1) * fh), B(cur * fh), A(cur * fh)]; if (p.every(Boolean)) { ctx.fillStyle = dark ? 'rgba(255,138,143,.5)' : 'rgba(255,255,255,.55)'; ctx.beginPath(); p.forEach((q, i) => i ? ctx.lineTo(q[0], q[1]) : ctx.moveTo(q[0], q[1])); ctx.fill(); } }
  ctx.strokeStyle = dark ? 'rgba(255,235,230,.55)' : 'rgba(255,255,255,.8)'; ctx.lineWidth = 1; ctx.beginPath(); if (st > 5) for (let i = 1; i < n; i++) { const p = A(i * fh), q = B(i * fh); if (p && q) { ctx.moveTo(p[0], p[1]); ctx.lineTo(q[0], q[1]); } } ctx.stroke();
  for (let i = 1; i <= n; i++) { if (i !== cur && i !== n && i % k && i !== 1) continue; const p = (lft ? A : B)((i - .5) * fh); if (!p) continue; const s = textSprite(String(i), i === cur ? 15 : 12, 700, i === cur ? (dark ? '#ff8a8f' : '#a3243b') : dark ? '#fff' : '#261b18', true); ctx.drawImage(s, p[0] - s.w - 1, p[1] - s.h / 2, s.w, s.h); }
}
function overlay(now) {
  if (now - labT > 170) { layout(); labT = now; labOld = false; } else labOld = true;
  ctx.setTransform(DPR, 0, 0, DPR, 0, 0); ctx.clearRect(0, 0, W, H); hits = []; if (!S.map) return;
  const put = (s, x, y) => ctx.drawImage(s, x - s.w / 2, y - s.h / 2, s.w, s.h), out = (q, m) => !q || q[0] < -m || q[0] > W + m || q[1] < -m || q[1] > H + m;
  for (const l of LAB) {
    const q = project(l.x, l.y, l.z || 0); if (out(q, 80)) continue;
    if (l.dr) { put(doorSprite(l.dr, l.num, l.shut, !!l.o), q[0], q[1]); hits.push({ x: q[0], y: q[1], r: 15, o: l.o, door: l.d }); continue; }
    if (l.st) { const b = project(l.x + l.st[2] * l.k, l.y + l.st[3] * l.k, 0); if (!b) continue; let an = Math.atan2(b[1] - q[1], b[0] - q[0]); if (an > Math.PI / 2) an -= Math.PI; if (an < -Math.PI / 2) an += Math.PI; ctx.save(); ctx.translate(q[0], q[1]); ctx.rotate(an); put(textSprite(l.t, l.size, 600, dark ? '#d9c8c0' : '#5b4640', true), 0, 0); ctx.restore(); continue; }
    if (l.cl) { const k = countSprite(l.ico, l.cl.length, l.cl.some(e => e.o && hasMen(e.o))); put(k, q[0], q[1]); hits.push({ x: q[0], y: q[1], r: 22, cl: l.cl }); continue; }
    if (l.ico) { const k = catSprite(l.ico, l.faint, l.big, l.o && hasMen(l.o)); if (l.t) { const s = textSprite(l.t, l.size, l.weight, l.col); put(s, q[0], q[1] + k.h / 2 + s.h / 2 - 2); } put(k, q[0], q[1]); hits.push({ x: q[0], y: q[1], r: 18, p: l.p, o: l.o }); continue; }
    const s = textSprite(l.t, l.size, l.weight, l.col); put(s, q[0], q[1] + l.oy);
    if (l.p) hits.push({ x: q[0], y: q[1], r: 20, p: l.p });
  }
  if (HB) floorMarks(HB, HF);
  for (let i = PINS.length - 1; i >= 0; i--) {
    const { o, sel, pin, t, sm } = PINS[i], p = project(...o.at); if (out(p, 90)) continue; const c = colorOf(o); if (sm && pin) { const k = mySprite(o), y = p[1] - stem(o, sel); if (!o.face) { ctx.strokeStyle = c; ctx.lineWidth = 2; ctx.beginPath(); ctx.moveTo(p[0], y); ctx.lineTo(p[0], p[1]); ctx.stroke(); } if (t) { const s = textSprite(...t); put(s, p[0], y + k.h / 2 + s.h / 2 - 2); } put(k, p[0], y); hits.push({ x: p[0], y, r: 18, o }); continue; }
    if (!pin) { ctx.fillStyle = '#fff'; ctx.beginPath(); ctx.arc(p[0], p[1], 7, 0, 7); ctx.fill(); ctx.fillStyle = c; ctx.beginPath(); ctx.arc(p[0], p[1], 5, 0, 7); ctx.fill(); hits.push({ x: p[0], y: p[1], r: 16, o }); continue; }
    const y = p[1] - stem(o, sel); if (!o.face) { ctx.strokeStyle = c; ctx.lineWidth = 2.5; ctx.beginPath(); ctx.moveTo(p[0], y); ctx.lineTo(p[0], p[1]); ctx.stroke(); ctx.fillStyle = c; ctx.beginPath(); ctx.arc(p[0], p[1], 3, 0, 7); ctx.fill(); } put(pinSprite(o, sel), p[0], y); hits.push({ x: p[0], y, r: 24, o });
    if (t) { const s = textSprite(...t); put(s, p[0], y - (sel ? 25 : 19) - s.h / 2); }
  }
  if (UI.route) UI.route.stops.forEach((e, i) => { const p = project(e[0], e[1], e[2]); if (out(p, 20)) return; const x = p[0] + 15, y = p[1] - (e[3] ? 14 : 44); ctx.fillStyle = '#fff'; ctx.beginPath(); ctx.arc(x, y, 11, 0, 7); ctx.fill(); ctx.fillStyle = '#1d5fbf'; ctx.beginPath(); ctx.arc(x, y, 9.5, 0, 7); ctx.fill(); ctx.fillStyle = '#fff'; ctx.font = '700 12px ' + FF; ctx.textAlign = 'center'; ctx.textBaseline = 'middle'; ctx.fillText(i + 1, x, y + .5); });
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
  { id: 'meet', name: 'Встреча', many: 'Встречи', icon: 'meet', color: '#0f6e6a', geom: 'point', f: ['date', 'time', 'meet', 'link', 'contacts', 'floor'] },
  { id: 'note', name: 'Заметка', many: 'Заметки', icon: 'note', color: '#b86a00', geom: 'point', f: ['date'] },
  { id: 'event', name: 'Событие', many: 'События', icon: 'event', color: '#7a3fb0', geom: 'point', f: ['date', 'time'] },
  { id: 'door', name: 'Вход', many: 'Входы', icon: 'door', color: '#19794f', geom: 'point', f: ['door', 'access', 'walk'] },
  { id: 'gate', name: 'Въезд', many: 'Въезды', icon: 'drive', color: '#0b7685', geom: 'point', f: ['access', 'walk'] },
  { id: 'parking', name: 'Парковка', many: 'Парковки', icon: 'parking', color: '#3a49c4', geom: 'point', f: ['access', 'places'] },
  { id: 'bar', name: 'Шлагбаум', many: 'Шлагбаумы', icon: 'gate', color: '#b3261e', geom: 'point', f: ['walk'] },
  { id: 'fence', name: 'Забор, стена', many: 'Заборы', icon: 'fence', color: '#7a4a2a', geom: 'line', f: ['walk'] },
  { id: 'pass', name: 'Проход, арка', many: 'Проходы', icon: 'arch', color: '#19794f', geom: 'line', f: [] },
  { id: 'zone', name: 'Зона', many: 'Зоны', icon: 'zone', color: '#d14b1f', geom: 'poly', f: ['color', 'walk'] },
  { id: 'route', name: 'Маршрут', many: 'Маршруты', icon: 'route', color: '#c2187a', geom: 'line', f: ['color'] }];
const COLORS = ['#a3243b', '#d14b1f', '#b86a00', '#5d7a12', '#19794f', '#0b7685', '#1d5fbf', '#3a49c4', '#7a3fb0', '#c2187a', '#5c5350'];
const TF = t => ({ ...t, f: t.org ? [...BASE[0].f, 'date'] : ['date'] });                       // поля своего типа
const ICONS = ['cap', 'med', 'bag', 'food', 'case', 'star', 'flag', 'key', 'alert', 'home', 'car', 'tree', 'box', 'bolt', 'wifi', 'org', 'pin'];
const allTypes = () => [...BASE, ...S.types];
const blocks = o => (o.walk || (o.type === 'fence' ? 'no' : 'yes')) === 'no';                        // мешает ли объект пешеходу
const isO = o => o.type === 'org' || !!typeOf(o).org;
const typeById = id => allTypes().find(t => t.id === id);
const typeOf = o => allTypes().find(t => t.id === o.type) || { id: o.type, name: 'Объект', many: 'Объекты', icon: 'pin', color: '#5c5350', geom: o.g ? 'line' : 'point', f: [] };
const colorOf = o => o.color || typeOf(o).color;
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const uid = () => Date.now().toString(36) + Math.random().toString(36).slice(2, 8);
function place(o) {                                                  // экранные координаты объекта из широты и долготы
  if (o.g) { o.pts = o.g.flatMap(p => toXY(p[0], p[1])); if (typeOf(o).geom === 'poly' && o.pts.length >= 6) { const c = center(o.pts); o.xy = inRing(o.pts, ...c) ? c : [o.pts[0], o.pts[1]]; } else { const k = Math.floor(o.pts.length / 4) * 2; o.xy = [o.pts[k], o.pts[k + 1]]; } o.z = 0; }
  else {
    o.xy = toXY(o.p[0], o.p[1]); const wall = S.map && (isO(o) || /^(meet|door|gate)$/.test(o.type)), b = !S.map ? null : wall ? S.nearB(...o.xy) : findAt(S.map.b, GRID, ...o.xy); o.b = wall ? b : null; o.face = null; o.at = null; if (isO(o)) { o.cg = catOf(o.cat, o.title, ''); if (o.cg === 'office' && o.type !== 'org') o.cg = catOf(typeOf(o).name, '', ''); }
    if (wall && b) { const g = o.type === 'meet' && orgOf(o), whole = isO(o) && o.osm && S.poi.get(o.osm); o.fl = flo(o.floor) ?? (g ? flo(g.floor) : null); if (!(whole && whole.bid && o.fl == null)) { const e = facade(b, ...o.xy, /door|gate/.test(o.type) ? 1 : o.fl); if (e) { o.face = e; o.at = [e.x, e.y, e.z]; o.z = e.z; } } }
    if (!o.at) o.z = o.type === 'camera' ? (o.height || 4) : b ? heightOf(b) : 0;
  }
  if (!o.at) o.at = [o.xy[0], o.xy[1], o.z];
  return o;
}
const named = (o, k) => nameK(o.title) === k || (o.al || []).some(a => nameK(a) === k);
const plain = o => { const { xy, pts, z, addP, delP, b, cg, face, at, fl, ...r } = o; return r; };
const pass = o => (!S.only.size || S.only.has(o.type)) && (!S.tags.size || (o.tags || []).some(t => S.tags.has(t))) && (!S.photo || o.ph > 0) && (!S.contact || (o.contacts || []).length > 0);
const filtering = () => S.only.size || S.tags.size || S.photo || S.contact;
const visible = () => S.cat ? S.objs.filter(o => UI.sel === o.id) : S.set.mine ? S.objs.filter(pass) : [];
// Есть с кем связаться и есть ли среди них руководитель (по должности)
const BOSS = /руковод|директор|начальн|владел|хозя|собственн|учредит|основател|заведующ|управляющ|президент|председат|глава|шеф|босс|\b(ceo|coo|director|head|manager|owner|founder|president|chief|boss)\b|տնօրեն|ղեկավար|պետ(?!ակ)|նախագահ|սեփականատեր|հիմնադիր|վարիչ|կառավարիչ/i, NOBOSS = /замест|(^|[^а-яё])зам([^а-яё]|$)|помощ|секретар|assistant|deputy|\bvice\b|տեղակալ|օգնական/i;
const menOf = o => (o.contacts || []).filter(c => c.n || c.p || c.e), bossOf = o => menOf(o).find(c => BOSS.test(c.r) && !NOBOSS.test(c.r)), hasMen = o => isO(o) && menOf(o).length > 0;
const manLine = o => { const c = bossOf(o) || menOf(o)[0]; return c ? [c.r, c.n || splitTel(c.p)[0] || c.p || c.e].filter(Boolean).join(': ') : ''; };
const byId = id => S.objs.find(o => o.id === id), orgOf = o => o.org ? byId(o.org) : null, camsOf = o => S.objs.filter(c => c.type === 'camera' && c.org === o.id), meetsOf = o => S.objs.filter(c => c.type === 'meet' && c.org === o.id);
const callList = o => { const g = orgOf(o), l = (o.contacts || []).map(c => ({ ...c })); if (g) { const cs = (g.contacts || []).filter(c => !o.con || c.id === o.con); l.push(...cs.map(c => ({ ...c, org: g.title }))); if (g.phone && !(o.con && cs.length)) l.push({ n: g.title, r: 'Телефон организации', p: g.phone }); } return l; };
const hay = o => { const g = orgOf(o); return [o.title, ...(o.al || []), typeOf(o).name, o.desc, o.addr, o.cat, o.phone, o.email, o.site, o.owner, g && g.title, ...(o.tags || []), ...[...(o.contacts || []), ...(g && g.contacts || [])].flatMap(c => [c.n, c.r, c.p, c.e])].filter(Boolean).join(' ').toLowerCase(); };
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
const photosOf = async id => Promise.all((await DB.run('photos', 'readonly', s => s.index('obj').getAll(id))).map(readPhoto));
const urls = new Set(); const purl = b => { const u = URL.createObjectURL(new Blob([b], { type: 'image/jpeg' })); urls.add(u); return u; };
const freeUrls = () => { for (const u of urls) URL.revokeObjectURL(u); urls.clear(); };

/* ───────── 10. Интерфейс ───────── */
const UI = { sel: null, draft: null, draw: null, me: null, q: '', build: null };
const sheet = $('#sheet'), body = $('#body'), foot = $('#foot');
let act = {};                                                        // обработчики кнопок текущего окна: data-a="имя"
const run = e => { const b = e.target.closest('[data-a]'); if (b) { const f = act[b.dataset.a] || ACT[b.dataset.a]; if (f) f(b.dataset.v, b); } };
document.addEventListener('click', run);
document.addEventListener('visibilitychange', () => { if (!document.hidden && S.map) chrome(); });   // новый день: пересчитать срочные
const bars = () => { const s = sheet.classList.contains('on'); $('#bar').hidden = s || !!UI.nav || !!UI.draw || !!UI.pick || !!UI.mark; $('#nav').hidden = s || !UI.nav || !!UI.draw || !!UI.pick || !!UI.mark; };
function open(title, html, buttons, handlers, cls = '') { if (UI.pick) { UI.pick = null; $('#place').hidden = true; } act = handlers || {}; UI.inCat = false; UI.onMe = null; UI.onInput = null; $('#sheet h2').textContent = title; body.innerHTML = html; foot.innerHTML = buttons || ''; body.scrollTop = 0; sheet.className = 'on ' + cls; bars(); }
function close(keep) { sheet.className = sheet.className.replace(/\bon\b/, ''); bars(); act = {}; UI.onInput = null; UI.build = null; UI.inCat = false; UI.onMe = null; if (!keep) { UI.sel = null; UI.draft = null; UI.rq = false; highlight(null); freeUrls(); buildShapes(); } document.activeElement && document.activeElement.blur(); scrollTo(0, 0);  if (UI.mark) markBar(); }
body.addEventListener('input', e => UI.onInput && UI.onInput(e)); body.addEventListener('change', e => UI.onInput && UI.onInput(e));
{ const h = $('#sheet header'); let y0 = null; h.addEventListener('pointerdown', e => { if (!e.target.closest('button')) { y0 = e.clientY; h.setPointerCapture(e.pointerId); sheet.style.transition = 'none'; } }); h.addEventListener('pointermove', e => { if (y0 != null) sheet.style.transform = `translateY(${Math.max(0, e.clientY - y0)}px)`; }); const end = e => { if (y0 == null) return; const d = e.clientY - y0; y0 = null; sheet.style.transition = sheet.style.transform = ''; if (d > 90) ACT.close(); }; h.addEventListener('pointerup', end); h.addEventListener('pointercancel', end); }
let tt; const toast = s => { const t = $('#toast'); t.textContent = s; t.className = 'on'; clearTimeout(tt); tt = setTimeout(() => t.className = '', 2800); };
const ask = (title, text, ok, no = 'Отмена') => new Promise(r => { const d = $('#dlg'); d.innerHTML = `<div role="alertdialog"><h2>${esc(title)}</h2><p class="m">${esc(text)}</p><div class="row"><button class="btn w" data-r="0">${esc(no)}</button><button class="btn p w" data-r="1">${esc(ok)}</button></div></div>`; d.hidden = false; d.onclick = e => { const b = e.target.closest('[data-r]'); if (b) { d.hidden = true; r(b.dataset.r === '1'); } }; });
const dotIcon = (t, men) => `<span class="ico${men ? ' hv' : ''}" style="background:${t.color}">${ic(t.icon, 22)}</span>`;

function chrome() {
  const n = S.objs.filter(pass).length;
  $('#find').innerHTML = ic('search', 22) + '<span>Улица, дом, мой объект</span>'; $('#find').dataset.a = 'list'; $('#find').dataset.v = 'focus';
  $('#unf').hidden = !filtering(); $('#unf').textContent = `${n} из ${S.objs.length} ×`; $('#unf').dataset.a = 'clear'; $('#unf').setAttribute('aria-label', 'Сбросить фильтр'); { const u = urgent().length; $('#urg').hidden = !u; $('#urg').textContent = 'Срочно: ' + u; $('#urg').dataset.a = 'urgent'; }
  $('#side').innerHTML = `<button data-a="tilt" aria-label="Наклон карты">${C.p < .3 ? '3D' : '2D'}</button><button id="north" data-a="north" aria-label="Север вверх">${ic('north')}</button><button data-a="me" class="${UI.watch ? 'on' : ''}" aria-label="Где я">${ic('me')}</button>`;
  $('#bar').innerHTML = `<button data-a="list">${ic('list')}Объекты</button><button class="main" data-a="add">${ic('plus')}Добавить</button><button data-a="more" aria-label="Настройки">${ic('gear')}</button>`;
  $('#sheet .x').innerHTML = ic('x', 20); $('#sheet .x').dataset.a = 'close'; relabel();
  const td_ = S.objs.filter(o => o.type === 'meet' && o.date === iso(new Date()) && o.st !== 'cancel' && o.st !== 'done').length, cur = CAT[S.cat];
  const h = (UI.route ? `<button class="on" data-a="unroute">${ic('route', 18)}Маршрут ×</button>` : '') + (cur ? `<button class="on" data-a="cat" data-v="">${ic(cur.i, 18)}${cur.n} ×</button><button data-a="cat" data-v="${cur.id}">Список</button>` : '') + (td_ ? `<button data-a="day">${ic('meet', 18)}Сегодня: ${td_}</button>` : '') + CATS.filter(c => c !== cur).map(c => `<button data-a="cat" data-v="${c.id}"><i style="color:${c.c}">${ic(c.i, 18)}</i>${c.n}</button>`).join('');
  if (UI.catH !== h) { UI.catH = h; $('#cats').innerHTML = h; if (cur || UI.route) $('#cats').scrollLeft = 0; }
}
function refresh() { UI.cv = (UI.cv || 0) + 1; buildShapes(); chrome(); }

const ACT = {
  async close() { if ((UI.draft || UI.rq) && UI.dirtyForm && !await ask('Закрыть без сохранения?', 'Введённые данные пропадут.', 'Закрыть', 'Остаться')) return; UI.dirtyForm = false; close(); },
  clear() { S.only.clear(); S.tags.clear(); S.photo = S.contact = false; refresh(); if (sheet.classList.contains('on') && UI.list) showList(); },
  tilt() { const f = C.p < .3; fly({ p: f ? .95 : 0 }, 500); },
  north() { fly({ b: 0 }, 450); },
  me() {
    if (UI.watch && !(UI.nav && !UI.nav.from)) { navigator.geolocation.clearWatch(UI.watch); UI.watch = 0; UI.me = null; return chrome(); }
    if (!navigator.geolocation) return toast('Геолокация недоступна'); let first = true;
    UI.watch = navigator.geolocation.watchPosition(p => { const [x, y] = toXY(p.coords.latitude, p.coords.longitude); UI.me = [x, y, p.coords.accuracy]; dirty = true; if (UI.nav) navMove(); if (first) { first = false; if (!inArea(x, y)) toast('Вы за пределами карты'); else if (!UI.onMe && !UI.nav) fly({ x, y, d: Math.min(C.d, 700) }); } if (UI.onMe) UI.onMe(); }, e => { if (e.code !== 1) { if (!UI.me) toast('Пока не удаётся определить место. Выйдите на открытое пространство.'); return; } navigator.geolocation.clearWatch(UI.watch); UI.watch = 0; UI.me = null; chrome(); if (UI.nav && !UI.nav.from) navAsk(true); toast(e.code === 1 ? 'Разрешите доступ к геопозиции в Настройках iPhone' : 'Не удалось определить место'); }, { enableHighAccuracy: true, maximumAge: 5000 }); chrome();
  },
  list(v) { showList(v === 'focus'); }, add() { pickType(); }, more() { showMore(); },
  obj(id) { const o = S.objs.find(o => o.id === id); if (o) showObj(o, true); },
  cat(v) { if (v) showCat(v); else { S.cat = ''; S.cf = {}; UI.onMe = null; if (UI.inCat) close(); refresh(); } }, day(v) { showDay(v || iso(new Date())); }, unroute() { UI.route = null; refresh(); },
};

/* Нажатия на карту */
UI.tap = (x, y) => {
  if (UI.draw) { if (UI.draw.geom === 'point') { const h = spot(x, y); if (h) fly({ x: C.x + h.x - (groundAt(W / 2, H / 2) || [C.x])[0], y: C.y + h.y - (groundAt(W / 2, H / 2) || [0, C.y])[1] }, 250); return; } const g = groundAt(x, y); if (g) addPt(g); return; }
  if (UI.draft) return; const pk = UI.pick;
  let best = null, bd = 1e9; for (const h of hits) { const d = Math.hypot(h.x - x, h.y - y); if (d < h.r && d < bd) { bd = d; best = h; } }
  if (best && best.cl) { const l = best.cl, a = l.map(e => [e.x, e.y]), sp = Math.max(...a.map(p => Math.hypot(p[0] - a[0][0], p[1] - a[0][1]))); if (sp < 25 || C.d < 160) return showGroup(l); return fly({ x: a.reduce((s, p) => s + p[0], 0) / a.length, y: a.reduce((s, p) => s + p[1], 0) / a.length, d: clamp(sp * 3, 120, C.d * .5) }, 500); }
  if (UI.mark) return markDoor(x, y);
  if (pk) { if (best && best.o && pk.ok(best.o)) return pk.hit({ o: best.o }); if (best && best.p && !(best.p.s > 0)) return pk.hit(best.p.own ? { o: best.p.own } : { p: best.p }); const b = pickBuilding(x, y); return b ? pk.house(b.b) : undefined; }
  if (best) return best.o ? showObj(best.o) : best.door ? showDoor(best.door) : showPoi(best.p);
  const b = pickBuilding(x, y); if (b) return showBuilding(b.b, b);
  const g = groundAt(x, y); if (g) { const px = g[2] * 2 * TAN / H * 14; for (const o of visible()) { if (!o.pts) continue; if (typeOf(o).geom === 'poly' ? inRing(o.pts, g[0], g[1]) : o.pts.some((v, i) => i % 2 === 0 && i + 3 < o.pts.length && segDist(g[0], g[1], v, o.pts[i + 1], o.pts[i + 2], o.pts[i + 3]) < px)) return showObj(o); } }
  if (sheet.classList.contains('on')) close();
};
UI.long = (x, y) => { if (UI.draw || UI.draft || UI.pick || UI.mark) return; const h = spot(x, y); if (h) pickType(h); };
function spot(x, y) { const b = pickBuilding(x, y); if (b) return b; const g = groundAt(x, y); if (g && !inArea(g[0], g[1])) { toast('Это место за пределами карты'); return null; } return g && { x: g[0], y: g[1], z: 0 }; }

/* Список, поиск, фильтры */
function showList(focus) {
  UI.list = true; const tags = [...new Set(S.objs.flatMap(o => o.tags || []))].sort((a, b) => a.localeCompare(b, 'ru'));
  const chip = (a, v, on, h) => `<button class="chip${on ? ' on' : ''}" data-a="${a}" data-v="${esc(v)}" aria-pressed="${!!on}">${h}</button>`;
  const cnt = {}; for (const o of S.objs) cnt[o.type] = (cnt[o.type] || 0) + 1;
  open('Объекты', segList('l') + `<input id="q" type="search" enterkeyhint="search" autocomplete="off" placeholder="Название, адрес, телефон, контакт" aria-label="Поиск" value="${esc(UI.q)}"><div style="height:10px"></div>
    <div class="chips">${chip('all', '', !filtering(), 'Все')}${allTypes().filter(t => cnt[t.id]).map(t => chip('type', t.id, S.only.has(t.id), `<i class="dot" style="background:${t.color}"></i>${esc(t.many || t.name)} ${cnt[t.id]}`)).join('')}${S.objs.some(o => o.ph) ? chip('photo', '', S.photo, 'С фото') : ''}${S.objs.some(o => (o.contacts || []).length) ? chip('contact', '', S.contact, 'С контактами') : ''}</div>
    ${tags.length ? `<div class="chips">${tags.map(t => chip('tag', t, S.tags.has(t), '#' + esc(t))).join('')}</div>` : ''}<div id="res"></div>`, '', {
    all: () => ACT.clear(), type: v => { S.only.has(v) ? S.only.delete(v) : S.only.add(v); refresh(); showList(); }, tag: v => { S.tags.has(v) ? S.tags.delete(v) : S.tags.add(v); refresh(); showList(); }, photo: () => { S.photo = !S.photo; refresh(); showList(); }, contact: () => { S.contact = !S.contact; refresh(); showList(); },
    b: i => { const b = S.map.b[+i], q = words(UI.q); close(); showBuilding(b, { x: b.c[0], y: b.c[1], z: heightOf(b) }, true, ((S.bld[b.id] || {}).c || []).some(c => q.length && q.every(x => [c.r, c.n, c.p, c.e, c.x].join(' ').toLowerCase().includes(x))) ? 'about' : undefined); }, st: i => { const l = S.map.streets[+i].l, k = l[Math.floor(l.length / 2)]; close(); fly({ x: k[0], y: k[1], d: 900 }); }, p: i => { close(); showPoi(S.map.p[+i], true); }, add: () => pickType(), wait: () => showWait(), wc: v => waitCard(v)
  }, 'tall');
  results(); UI.onInput = e => { if (e.target.id === 'q' && e.type === 'input') { UI.q = e.target.value; results(); } }; if (focus) $('#q').focus();
}
function results() {
  const w = words(UI.q), ok = s => w.every(x => s.includes(x)); let h = '';
  const mine = S.objs.filter(o => pass(o) && ok(hay(o))).sort((a, b) => b.t - a.t);
  const li = (a, v, i, t, s) => `<button class="li" data-a="${a}" data-v="${esc(v)}">${i}<span><b>${esc(t)}</b><span class="m s">${esc(s)}</span></span></button>`, gi = n => `<span class="ico" style="background:var(--card);color:var(--ink)">${ic(n, 22)}</span>`;
  if (mine.length) h += (w.length ? '<h3>Мои объекты</h3>' : '') + mine.slice(0, 200).map(o => li('obj', o.id, dotIcon({ color: colorOf(o), icon: typeOf(o).icon }, hasMen(o)), o.title || typeOf(o).name, [typeOf(o).name, orgOf(o) && orgOf(o).title, o.date && day(o.date) + (o.time ? ' ' + o.time : ''), o.addr].filter(Boolean).join(' · '))).join('') + (mine.length > 200 ? `<p class="m s">Показаны первые 200 из ${mine.length}. Уточните поиск.</p>` : '');
  if (w.length && UI.q.trim().length > 2) { const Q = UI.q.trim().toLowerCase(), cs = CATS.filter(c => c.n.toLowerCase().includes(Q) || c.r.test(Q) || (c.q && c.q.test(Q))); if (cs.length) h = '<h3>Категории</h3>' + cs.slice(0, 3).map(c => li('cat', c.id, `<span class="ico" style="background:${c.c}">${ic(c.i, 22)}</span>`, c.n, 'На карте: ' + catList(c.id).length)).join('') + h; }
  if (w.length && UI.q.trim().length > 1) {
    const Q = UI.q.trim().toLowerCase(), sc = n => { const l = n.toLowerCase(); return l === Q ? 0 : l.startsWith(Q) ? 1 + l.length / 1e3 : 2 + l.length / 1e3; }, rank = (l, f, n) => l.map(e => [e, sc(f(e[0]))]).sort((a, b) => a[1] - b[1]).slice(0, n).map(e => e[0]);
    let st = S.map.streets.map((s, i) => [s, i]).filter(([s]) => ok(s.q)), bs = [], ps = [];
    S.map.b.forEach((b, i) => { if (!b.of && (b.n || b.a) && ok(b.q + ' ' + b.a.toLowerCase())) bs.push([b, i]); }); S.map.p.forEach((p, i) => { if (!p.own && ok(p.q + ' ' + (p.a || '').toLowerCase())) ps.push([p, i]); });
    st = rank(st, s => s.n, 6); bs = rank(bs, b => b.a && ok(b.a.toLowerCase()) ? b.a : b.n || b.a, 25); ps = rank(ps, p => p.n, 25);
    if (st.length + bs.length + ps.length) h += '<h3>На карте</h3>' + st.map(([s, i]) => li('st', i, gi('street'), s.n, 'Улица')).join('') + bs.map(([b, i]) => li('b', i, gi('org'), b.n || b.a, b.n ? b.a || 'Здание' : 'Здание')).join('') + ps.map(([p, i]) => li('p', i, gi('pin'), p.n, [p.o ? '' : p.k || POI[p.c], p.a].filter(Boolean).join(' · '))).join('');
  }
  if (S.wait.length && !filtering()) { if (!w.length) h = li('wait', '', gi('list'), 'Без места на карте', 'Компаний из контактов: ' + S.wait.length) + h; else { const l = S.wait.filter(e => ok(waitHay(e))); if (l.length) h = '<h3>Контакты без места на карте</h3>' + l.slice(0, 30).map(e => li('wc', e.id, gi('org'), e.n, e.c.filter(c => ok([e.n, c.n, c.r, c.p, c.e].join(' ').toLowerCase())).slice(0, 3).map(c => c.n || c.p).join(', ') || men(e.c.length))).join('') + h; } }
  if (w.length) { const l = []; for (const [id, v] of Object.entries(S.bld)) { const c = (v.c || []).find(c => ok([c.r, c.n, c.p, c.e, c.x].join(' ').toLowerCase())); if (c) { const i = S.map.b.findIndex(b => b.id === id); if (i >= 0) l.push([i, c]); } } if (l.length) h += '<h3>Владельцы и управление</h3>' + l.slice(0, 30).map(([i, c]) => li('b', i, gi('home'), c.n || c.r, [c.n && c.r, S.map.b[i].n || S.map.b[i].a || 'Здание'].filter(Boolean).join(' · '))).join(''); }
  if (!h) h = w.length || filtering() ? '<p class="m">Ничего не нашлось. Проверьте написание или сбросьте фильтр.</p>' : `<p class="m">Здесь появятся ваши организации, камеры и заметки. Нажмите «Добавить» или удерживайте палец на нужном месте карты.</p><button class="btn p" data-a="add">${ic('plus')}Добавить объект</button>`;
  $('#res').innerHTML = h;
}
/* Поиск по критериям: категория, открыто сейчас, есть телефон, ближе ко мне */
const catOk = (e, f) => (!f.open || (openNow(e.hr) || {}).on) && (!f.phone || e.ph) && (!f.boss || e.boss) && (!f.men || e.men);
const catList = id => [...S.objs.filter(o => isO(o) && o.cg === id).map(o => ({ o, n: o.title || 'Без названия', k: o.cat, a: o.addr, f: o.fl, men: hasMen(o), boss: !!bossOf(o), ph: o.phone, hr: o.hours, x: o.xy[0], y: o.xy[1] })), ...S.map.p.map((p, i) => ({ p, i, n: p.n, k: p.k, a: p.a, f: p.fl, ph: p.ph, hr: p.hr, x: p.x, y: p.y })).filter(e => !e.p.s && !e.p.own && !e.p.o && e.p.g === id)], catShown = () => { const f = S.cf, k = [S.cat, f.open, f.phone, f.boss, f.men, S.map.date, S.objs.length, FV, Math.floor(Date.now() / 6e4), UI.cv].join(); if (catShown.k !== k) { catShown.k = k; catShown.l = catList(S.cat).filter(e => catOk(e, f)); } return catShown.l; };
const catRow = (e, c, me) => `<button class="li" data-a="ci" data-v="${e.o ? 'o' + esc(e.o.id) : 'p' + e.i}"><span class="ico${e.men ? ' hv' : ''}" style="background:${c.c}">${ic(c.i, 22)}</span><span><b>${esc(e.n)}</b>${e.men ? `<span class="s ok">${esc(manLine(e.o))}</span>` : ''}<span class="m s">${esc([me && meters(e.d), e.k !== e.n && e.k, e.f != null && 'этаж ' + e.f, e.a].filter(Boolean).join(' · '))}</span>${e.hr && openLabel(e.hr) ? `<span class="s ${openNow(e.hr).on ? 'ok' : 'm'}">${esc(openLabel(e.hr))}</span>` : ''}</span></button>`, catGo = v => { if (v[0] === 'o') showObj(byId(v.slice(1)), true); else showPoi(S.map.p[+v.slice(1)], true); };
function showGroup(l) { const c = CAT[S.cat]; UI.list = false; UI.sel = null; highlight(null); open(c.n + ' здесь: ' + l.length, l.map(e => catRow(e, c)).join(''), '', { ci: catGo }, 'half'); }
function showCat(id) {
  const c = CAT[id]; if (!c) return; if (S.cat !== id) S.cf = {}; UI.list = false; UI.sel = null; highlight(null); S.cat = id; const all = catList(id), f = S.cf; let l = all.filter(e => catOk(e, f)); const me = f.near && UI.me; for (const e of l) e.d = me ? Math.hypot(e.x - me[0], e.y - me[1]) : 0;
  l.sort((a, b) => me ? a.d - b.d : a.n.localeCompare(b.n, 'ru', { numeric: true })); const chip = (k, t) => `<button class="chip${f[k] ? ' on' : ''}" data-a="cf" data-v="${k}" aria-pressed="${!!f[k]}">${t}</button>`, noH = all.filter(e => !e.hr).length, noR = f.boss ? all.filter(e => e.men && !e.boss && catOk(e, { ...f, boss: 0 })).length : 0;
  open(c.n, `<div class="chips" style="flex-wrap:wrap;overflow:visible">${chip('open', 'Открыто сейчас')}${chip('phone', 'Есть телефон')}${chip('near', 'Ближе ко мне')}${chip('boss', 'Контакт руководителя')}${chip('men', 'Есть контакт')}</div>${f.near && !me ? '<p class="m s">Определяю, где вы…</p>' : ''}<p class="m s">${l.length === all.length ? 'Найдено: ' + all.length : `Подходит ${l.length} из ${all.length}`} на вашем участке${f.open && noH ? `. Ещё у ${noH} часы работы неизвестны` : ''}</p>${noR ? `<p class="m s">Ещё у ${noR} есть контакты, но должность руководителя не указана. Чтобы они попали сюда, откройте организацию, нажмите «Изменить» и впишите должность.</p>` : ''}${l.slice(0, 300).map(e => catRow(e, c, me)).join('') || '<p class="m">По этим условиям ничего нет. Уберите один из фильтров.</p>'}`, '', {
    ci: catGo,
    cf: k => { f[k] = !f[k]; if (k === 'near' && f.near && !UI.me && !UI.watch) ACT.me(); showCat(id); }
  }, 'half');
  UI.inCat = true; if (f.near && !UI.me) UI.onMe = () => { UI.onMe = null; if (UI.inCat && S.cat === id) showCat(id); }; refresh();
}
const POI = { m: 'Станция', a: 'Место', s: 'Магазин', t: 'Достопримечательность', o: 'Организация', g: 'Парк или площадь', w: 'Водоём' };

/* Карточки */
// Номер для WhatsApp: только мобильные. Армянские коды операторов — по плану нумерации, у чужих стран решает сам WhatsApp
function waNum(v) { const r = String(v || ''), d0 = r.replace(/\D/g, ''); let d = d0; if (/^\s*\+/.test(r)) { } else if (d.startsWith('00')) d = d.slice(2); else if (d.length === 9 && d[0] === '0') d = '374' + d.slice(1); else if (d.length === 8) d = '374' + d; else if (d.length === 11 && d[0] === '8') d = '7' + d.slice(1); else if (d.length < 11) return ''; if (d.startsWith('374')) return d.length === 11 && /^(33|4[13-69]|5[05]|66|7[79]|88|9)/.test(d.slice(3)) ? d : ''; if (/^7[^9]/.test(d)) return ''; return d.length > 9 && d.length < 16 ? d : ''; }
const waUrl = n => isIOS() ? 'whatsapp://send?phone=' + n : 'https://wa.me/' + n;
const telLinks = v => splitTel(v).map(p => `<a href="tel:${esc(p.replace(/[^\d+*#]/g, ''))}">${esc(p)}</a>${waNum(p) ? ` · <a class="wa2" href="${waUrl(waNum(p))}">WhatsApp</a>` : ''}`).join('<br>') || esc(v);
const siteLink = v => `<a href="${esc(/^https?:\/\//i.test(v) ? v : 'https://' + v)}" target="_blank" rel="noopener">${esc(String(v).replace(/^https?:\/\/(www\.)?/i, '').replace(/\/$/, ''))}</a>`;
const hoursHtml = v => { const l = openLabel(v), n = openNow(v); return (l ? `<b class="${n.on ? 'ok' : 'm'}">${l}</b><br>` : '') + esc(hoursText(v)); };
const goBtn = `<button class="btn p" style="width:100%;margin:4px 0 12px" data-a="nav">${ic('walk', 20)}Как дойти</button>`;
const callBtns = (v, n) => { const p = splitTel(v)[0] || v, w = waNum(p); return !p ? '<span class="m s">нет номера</span>' : (w ? `<a class="rb wa" href="${waUrl(w)}" aria-label="Написать в WhatsApp: ${esc(n)}">${ic('chat', 20)}<small>WA</small></a>` : '') + `<a class="rb" href="tel:${esc(p.replace(/[^\d+*#]/g, ''))}" aria-label="Позвонить: ${esc(n)}">${ic('phone', 22)}</a>`; };
const callRow = c => { const l = splitTel(c.p); return (l.length > 1 ? l : [c.p]).map((p, i) => callOne({ ...c, p, e: i ? '' : c.e })).join(''); };
const callOne = c => `<div class="li call"><span><b>${esc(c.n || c.r)}</b><span class="m s">${esc([c.n && c.r, c.org].filter(Boolean).join(' · '))}</span>${c.p ? `<span class="s">${esc(splitTel(c.p)[0] || c.p)}</span>` : ''}${c.e ? `<a class="s" style="display:block;overflow-wrap:anywhere" href="mailto:${esc(String(c.e).split(/[;,]/)[0])}">${esc(c.e)}</a>` : ''}</span>${callBtns(c.p, c.n || c.r)}</div>`;
const findLink = (n, a) => `<a class="btn w" style="margin:6px 0 10px;width:100%" target="_blank" rel="noopener" href="https://www.google.com/search?q=${encodeURIComponent([n, a, 'Ереван телефон часы работы'].filter(Boolean).join(' '))}">${ic('search', 20)}Найти в интернете</a>`;
const floorPick = (b, cur) => { const n = Math.min(40, Math.max(floorsOf(b) + (b.e && !S.floors[b.id] ? 3 : 0), cur || 0)); return `<span class="lab">${cur == null ? 'Этаж не указан. Выберите:' : 'Этаж'}</span><div class="chips fl">${[-1, ...Array.from({ length: n }, (_, i) => i + 1)].map(i => `<button class="chip${i === cur ? ' on' : ''}" data-a="fl" data-v="${i}" aria-pressed="${i === cur}" aria-label="Этаж ${i}">${i}</button>`).join('')}</div>`; };
const showChip = () => { const c = body.querySelector('.fl .on'); if (c) c.parentNode.scrollLeft = c.offsetLeft - 120; };
const look = e => e && e.face && C.p > .3 && e.face.nx * Math.sin(C.b) + e.face.ny * Math.cos(C.b) > -.25 ? { b: Math.atan2(-e.face.nx, -e.face.ny) } : {};                                  // повернуть карту к нужному фасаду
async function showObj(o, go) {
  UI.list = false; const t = typeOf(o); UI.sel = o.id; const org = isO(o); highlight(org || o.type === 'meet' ? o.b : null, o.fl);
  const rows = []; const r = (k, v) => v && rows.push(`<dt>${k}</dt><dd>${v}</dd>`);
  r('Вид', esc(o.cat)); r('В контактах', esc((o.al || []).join(', '))); r('Адрес', esc(o.addr)); if (!o.b || !org) r('Этаж', esc(o.floor)); r('Телефон', o.phone && telLinks(o.phone)); r('Часы', o.hours && hoursHtml(o.hours)); r('Сайт', o.site && siteLink(o.site)); r('Почта', o.email && `<a href="mailto:${esc(o.email)}">${esc(o.email)}</a>`); r('Дата', o.date && (o.type === 'meet' ? wday(o.date) + ', ' : '') + day(o.date) + (o.time ? ', ' + esc(o.time) + (o.type === 'meet' ? '–' + hhmm(endOf(o)) : '') : '')); if (o.type === 'meet') { r('Статус', MST[o.st || 'plan']); const g = orgOf(o); r('Организация', g && `<button class="lnk" data-a="obj" data-v="${esc(g.id)}">${esc(g.title || 'Без названия')}</button>`); } r('Доступ', esc(o.access)); if ((t.f || []).includes('walk') || o.walk) r('Пешеход', blocks(o) ? '<b class="bad">не пройдёт</b>, маршруты идут в обход' : 'пройдёт'); r('Мест', esc(o.places));
  const g = o.type === 'camera' && orgOf(o);
  if (o.type === 'camera') { r('Состояние', esc(o.status)); r('Обзор', `направление ${o.dir || 0}°, угол ${o.fov}°, до ${o.range} м`); if (S.set.vis !== false) { const v = camVis(o), nb = v.by.filter(b => b.a || b.n).map(b => b.n || b.a); r('Видно', `<b>${Math.round(v.share * 100)}%</b> сектора, ${Math.round(v.area).toLocaleString('ru')} м² земли${v.share < .995 && nb.length ? `<br><span class="m s">Закрывают: ${esc([...new Set(nb)].slice(0, 3).join('; '))}</span>` : ''}${v.inside ? '<br><span class="m s">Камера стоит в глубине здания, его стены не учтены. Передвиньте её к фасаду.</span>' : ''}`); }
    r('Высота', o.height && o.height + ' м'); r('Архив', o.keep && days(o.keep)); r('Владелец', esc(o.owner)); r('Организация', g && `<button class="lnk" data-a="obj" data-v="${esc(g.id)}">${esc(g.title || 'Без названия')}</button>`); }
  if (t.geom === 'poly') r('Площадь', Math.round(Math.abs(area(o.pts))).toLocaleString('ru') + ' м²'); if (t.geom === 'line') r('Длина', meters(lenOf(o.pts)));
  r('Метки', (o.tags || []).map(x => '#' + esc(x)).join(' ')); if (o.p) r('Координаты', o.p.map(v => v.toFixed(6)).join(', '));
  let who = ''; if (o.type === 'camera') { const l = callList(o); who = '<h3 style="margin-top:4px">Кому звонить по этой камере</h3>' + (l.length ? l.map(callRow).join('') : '<p class="m s">Пока никого. Свяжите камеру с организацией или добавьте человека.</p>') + `<div class="row" style="margin:10px 0 14px"><button class="btn w" data-a="edit">${g ? 'Сменить организацию' : 'Связать с организацией'}</button><button class="btn w" data-a="con">${ic('plus', 20)}Человек</button></div>${S.wait.length ? `<button class="btn" style="margin:0 0 14px" data-a="wc">${ic('list', 20)}Из контактов iPhone</button>` : ''}`; who += `<h3>Запросы записей</h3>${(o.reqs || []).slice().sort((a, b) => !!DONE[a.s] - !!DONE[b.s] || b.t - a.t).map(q => reqRow({ o, q })).join('')}<button class="btn p" style="width:100%;margin:10px 0 14px" data-a="nreq">Запросить запись</button>`; }
  const cams = o.p && !org && !/^(camera|meet)$/.test(o.type) ? S.objs.filter(c => c.type === 'camera') : []; if (cams.length) { const l = cams.filter(c => sees(c, ...o.xy)); who = '<h3>Камеры, которые видят это место</h3>' + (l.map(c => `<button class="li" data-a="ask" data-v="${esc(c.id)}">${dotIcon(typeOf(c))}<span><b>${esc(c.title || 'Камера')}</b><span class="m s">Запросить запись</span></span>${ic('right', 20)}</button>`).join('') || '<p class="m s">Ни одна из добавленных камер сюда не смотрит.</p>'); }
  if (org) { const cs = camsOf(o); who = '<h3>Руководитель и контакты</h3>' + (o.contacts || []).map(callRow).join('') + `<button class="btn" style="margin:10px 0 4px" data-a="con">${ic('plus', 20)}${(o.contacts || []).length ? 'Ещё контакт' : 'Добавить руководителя'}</button>${S.wait.length ? `<button class="btn" style="margin:6px 0 4px" data-a="wc">${ic('list', 20)}Из контактов iPhone</button>` : ''}${(o.contacts || []).length ? `<button class="btn" style="margin:6px 0 4px" data-a="mm">${ic('undo', 20)}Перенести в другую точку</button>` : ''}<h3>Камеры организации</h3>${cs.map(c => `<button class="li" data-a="obj" data-v="${esc(c.id)}">${dotIcon(typeOf(c))}<span><b>${esc(c.title || 'Камера')}</b><span class="m s">${esc([c.status, c.addr].filter(Boolean).join(' · '))}</span></span></button>`).join('')}<button class="btn" style="margin:10px 0 14px" data-a="cam">${ic('plus', 20)}Камера</button><h3>Встречи</h3>${meetsOf(o).sort(byTime).map(m => meetRow(m, true)).join('')}<button class="btn" style="margin:10px 0 14px" data-a="meet">${ic('plus', 20)}Назначить встречу</button>`; }
  if (!org && !/^(camera|meet)$/.test(o.type) && ((o.contacts || []).length || (S.wait.length && !NOJOIN.test(o.type)))) who = '<h3>Контакты</h3>' + (o.contacts || []).map(callRow).join('') + `${S.wait.length ? `<button class="btn" style="margin:6px 0 14px" data-a="wc">${ic('list', 20)}Из контактов iPhone</button>` : ''}` + who;
  if (o.type === 'meet') { const l = callList(o), added = o.cal && o.cal === calKey(o); who = '<h3>С кем</h3>' + (l.length ? l.map(callRow).join('') : '<p class="m s">Люди не указаны.</p>') + `<button class="btn" style="margin:10px 0 14px" data-a="con">${ic('plus', 20)}Человек</button><h3>Напоминание</h3><p class="${o.cal && !added ? 'bad' : 'm s'}">${added ? 'Передано в календарь iPhone. Проверьте, что запись там появилась.' : o.cal ? 'Встреча изменилась после добавления в календарь. Удалите там старую запись и добавьте новую.' : 'Чтобы iPhone напомнил о встрече, добавьте её в календарь.'}</p>${o.time ? `<button class="btn${added ? '' : ' p'}" style="width:100%;margin-bottom:14px" data-a="mcal">${ic('cal', 20)}${added ? 'Добавить ещё раз' : 'В календарь'}</button>` : '<p class="m s">Сначала укажите время.</p>'}<h3>Итог</h3><div class="chips">${Object.entries(MST).map(([k, n]) => `<button class="chip${k === (o.st || 'plan') ? ' on' : ''}" data-a="mst" data-v="${k}">${n}</button>`).join('')}</div>`; }
  open(o.title || t.name, `<p class="m" style="display:flex;align-items:center;gap:8px"><i class="dot" style="background:${colorOf(o)}"></i>${esc(t.name)}</p>${o.type === 'camera' ? who : ''}${o.desc ? `<p class="txt">${esc(o.desc)}</p>` : ''}<dl>${rows.join('')}</dl>${goBtn}${org && o.b ? floorPick(o.b, o.fl) : ''}${org ? (o.phone && o.hours ? '' : findLink(o.title, o.addr)) + who : o.type === 'camera' ? '' : who}<div class="ph" id="ph"></div>`,
    `<button class="btn w" data-a="edit">Изменить</button><button class="btn" data-a="move" aria-label="Переместить">${ic('pin')}</button><button class="btn d" data-a="del" aria-label="Удалить">${ic('trash')}</button>`, {
    edit: () => form({ ...o, contacts: (o.contacts || []).map(c => ({ ...c })) }), move: () => { close(true); startDraw(t, o); }, con: () => contactForm(o), wc: () => showWait({ o }), mm: () => moveMen(o), nreq: () => reqForm(o), ask: v => reqForm(byId(v), null, { date: o.date || iso(new Date()), a: o.time || '', x: o.title || '' }),
    nav: () => navTo({ x: o.xy[0], y: o.xy[1], b: o.b || findAt(S.map.b, GRID, ...o.xy), n: o.title || t.name }), fl: async v => { const b = o.b; if (o.fl === +v) delete o.floor; else o.floor = v; if (await commit(o)) { if (b) reseat(b); showObj(o); showChip(); } }, meet: () => { close(true); create(typeById('meet'), { x: o.xy[0], y: o.xy[1], z: 0 }, { org: o.id, title: '' }); },
    mcal: () => meetCal([o]), mst: async v => { o.st = v; if (await commit(o)) showObj(o); },
    cam: () => { close(true); create(BASE[1], { x: o.xy[0], y: o.xy[1], z: 4 }, { org: o.id, title: 'Камера: ' + (o.title || 'организация') }); },
    del: async () => {
      const cs = isO(o) ? camsOf(o) : []; if (!await ask('Удалить объект?', `«${o.title || t.name}» и его фото удалятся с телефона.${(o.reqs || []).length ? ` Удалится и журнал запросов по этой камере (${o.reqs.length}).` : ''}${cs.length ? ` Камеры (${cs.length}) останутся, но без связи с организацией.` : ''}`, 'Удалить')) return;
      for (const c of isO(o) ? [...cs, ...meetsOf(o)] : []) { delete c.org; delete c.con; await putObj(c); place(c); } for (const p of await photosOf(o.id)) await DB.run('photos', 'readwrite', s => s.delete(p.id)); await DB.run('objs', 'readwrite', s => s.delete(o.id)); S.objs = S.objs.filter(q => q !== o); linkOsm(); navDirty(); if (o.b) reseat(o.b); close(); refresh(); toast('Удалено');
    },
    pic: v => viewPhoto(v)
  }, 'half');
  buildShapes(); if (go) { const L = o.pts ? Math.max(...o.pts.map((v, i) => Math.abs(v - o.xy[i % 2]))) : 0; fly({ x: o.at[0], y: o.at[1], z: o.z, d: o.pts ? clamp(L * 6, 300, 4000) : clamp(Math.min(C.d, o.face ? 240 : 480), o.b ? heightOf(o.b) * 3 : (o.z || 0) * 3.5, 1200), ...look(o) }, 800, .28); }
  showChip();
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
const segList = k => `<div class="seg"><button data-a="list" class="${k === 'l' ? 'on' : ''}">Объекты</button><button data-a="journal" class="${k === 'j' ? 'on' : ''}">Журнал${(n => n ? ' · ' + n : '')(allReqs().filter(e => !DONE[e.q.s]).length)}</button><button data-a="day" class="${k === 'd' ? 'on' : ''}">Встречи</button></div>`;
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
const ictx = v => String(v).replace(/\\/g, '\\\\').replace(/\r?\n/g, '\\n').replace(/([,;])/g, '\\$1'), utc = d => d.toISOString().replace(/[-:]|\.\d+/g, '');
const evn = (d, t) => new Date(`${d}T${t}:00+04:00`);                 // время Еревана
function icsFile(evs) {
  const fold = l => { const o = []; let c = '', n = 0; for (const ch of l) { const k = te.encode(ch).length; if (n + k > 73) { o.push(c); c = ' '; n = 1; } c += ch; n += k; } o.push(c); return o.join('\r\n'); };
  return ['BEGIN:VCALENDAR', 'VERSION:2.0', 'PRODID:-//Kentron 3D//RU', 'METHOD:PUBLISH', ...evs.flatMap(e => ['BEGIN:VEVENT', 'UID:' + e.id + '@kentron3d', 'DTSTAMP:' + utc(new Date()), 'DTSTART:' + utc(e.from), 'DTEND:' + utc(e.to), 'SUMMARY:' + ictx(e.title), 'LOCATION:' + ictx(e.loc || ''), 'DESCRIPTION:' + ictx(e.text || ''), ...(e.rem >= 0 ? ['BEGIN:VALARM', 'ACTION:DISPLAY', `TRIGGER:${e.rem ? '-PT' + e.rem + 'M' : 'PT0S'}`, 'DESCRIPTION:' + ictx(e.title), 'END:VALARM'] : []), 'END:VEVENT']), 'END:VCALENDAR'].map(fold).join('\r\n') + '\r\n';
}
const isIOS = () => /iP(hone|ad|od)/.test(navigator.userAgent) || (/Mac/.test(navigator.userAgent) && navigator.maxTouchPoints > 1), isApp = () => navigator.standalone || matchMedia('(display-mode:standalone)').matches;
/* Приложение со значка не умеет само открыть календарь, поэтому событие передаём странице cal.html в Safari. Данные идут после «#» и на сервер не отправляются. */
function toCal(ics, name, done) {
  const file = () => giveFile(new File([ics], name, { type: 'text/calendar' })); if (!isIOS()) { done && done(); return file(); }
  const u8 = te.encode(ics); let bin = ''; for (const c of u8) bin += String.fromCharCode(c); const url = new URL('cal.html', location.href).href.split('#')[0] + '#' + btoa(bin).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
  const d = $('#dlg'); d.innerHTML = `<div role="dialog"><h2>В календарь iPhone</h2><p class="m">Откроется Safari. Нажмите там «Добавить в Календарь», затем «Добавить». Если Safari не открылся, отправьте событие файлом.</p><p class="m s">Запись в календаре не шифруется и видна без PIN-кода.</p><div style="display:grid;gap:10px"><a class="btn p" data-r="1" ${isApp() ? '' : 'target="_blank" '}href="${esc(isApp() ? url.replace(/^https:/, 'x-safari-https:') : url)}">Открыть Safari</a><button class="btn" data-r="2">Отправить файлом</button><button class="btn" data-r="0">Отмена</button></div></div>`; d.hidden = false;
  d.onclick = e => { const b = e.target.closest('[data-r]'); if (!b) return; if (b.dataset.r !== '0' && done) done(); if (b.dataset.r === '2') file(); setTimeout(() => { d.hidden = true; }, b.dataset.r === '1' ? 400 : 0); };
}
function toCalendar(o, q) {                                          // напоминание накануне удаления записи, в 10:00
  const now = new Date(), t = iso(now); let d = addDays(q.until, -1), h = 10; if (d <= t) { d = t; h = Math.min(23, Math.max(10, now.getHours() + 1)); } const from = evn(d, String(h).padStart(2, '0') + ':00');
  const cl = callList(o).filter(c => c.p).map(c => [c.n, c.r, c.p].filter(Boolean).join(', ')).join('\n');
  toCal(icsFile([{ id: q.id, from, to: new Date(+from + 18e5), title: 'Забрать запись: ' + (o.title || 'камера'), loc: o.addr, text: `Запись за ${whenReq(q)}. Хранится до ${day(q.until)}.${cl ? '\nЗвонить: ' + cl : ''}`, rem: 0 }]), 'zapros-zapisi.ics');
}
/* Встречи: { date, time, dur, rem, st, org, contacts, cal } */
const MST = { plan: 'Запланирована', done: 'Состоялась', cancel: 'Отменена' }, REM = [[-1, 'Не напоминать'], [0, 'В момент встречи'], [10, 'За 10 минут'], [30, 'За 30 минут'], [60, 'За час'], [120, 'За 2 часа'], [1440, 'За день']];
const mins = t => { const [h, m] = String(t || '').split(':').map(Number); return h * 60 + (m || 0); }, endOf = o => mins(o.time) + (o.dur || 60), wday = d => ['Вс', ...DR_.slice(0, 6)][new Date(d + 'T00:00:00Z').getUTCDay()], byTime = (a, b) => ((a.date || '') + (a.time || '99')).localeCompare((b.date || '') + (b.time || '99'));
const calKey = o => [o.date, o.time, o.dur, o.rem, o.title, o.addr].join('|'), meetName = o => o.title || (orgOf(o) ? 'Встреча: ' + orgOf(o).title : 'Встреча');
const meetRow = (o, d) => { const g = orgOf(o); return `<button class="li" data-a="obj" data-v="${esc(o.id)}"><span class="tm">${esc(o.time || '—')}</span><span><b${o.st === 'cancel' ? ' style="text-decoration:line-through"' : ''}>${esc(meetName(o))}</b><span class="m s">${esc([d && o.date && day(o.date), g && o.title && g.title, o.addr, o.st && o.st !== 'plan' && MST[o.st]].filter(Boolean).join(' · '))}</span></span>${ic('right', 20)}</button>`; };
/* Команда в приложении Apple «Команды» получает встречу словарём и сама создаёт запись в календаре */
const SC = 'Кентрон', iso4 = d => new Date(+d + 144e5).toISOString().slice(0, 19) + '+04:00';
const scUrl = e => 'shortcuts://run-shortcut?name=' + encodeURIComponent(SC) + '&input=text&text=' + encodeURIComponent(JSON.stringify({ 'Название': e.title, 'Начало': iso4(e.from), 'Конец': iso4(e.to), 'Место': e.loc || '', 'Заметки': e.text || '' }));
const meetEv = o => { const from = evn(o.date, o.time), g = orgOf(o), cl = callList(o).map(c => [c.n, c.r, c.p].filter(Boolean).join(', ')).join('\n'); return { id: o.id, from, to: new Date(+from + (o.dur || 60) * 6e4), title: meetName(o), loc: [g && g.title, o.addr, o.fl != null && 'этаж ' + o.fl].filter(Boolean).join(', '), text: [o.desc, cl].filter(Boolean).join('\n'), rem: o.rem ?? 30 }; };
const scRun = async o => { const u = scUrl(meetEv(o)); o.cal = calKey(o); await commit(o); location.href = u; };
function showCal() {
  UI.list = false; const st = (n, h) => `<div class="step"><b>${n}</b><div>${h}</div></div>`, k = x => `<b>${x}</b>`, test = scUrl({ title: 'Проверка Кентрон 3D', from: new Date(Math.ceil(Date.now() / 36e5) * 36e5 + 864e5), to: new Date(Math.ceil(Date.now() / 36e5) * 36e5 + 882e5), loc: 'Ереван', text: 'Эту запись можно удалить' });
  open('Встречи сразу в календарь', `<p>Нужно один раз создать команду. После этого каждая новая встреча сама попадёт в календарь, Safari не понадобится.</p>
    ${st(1, `Откройте приложение Apple ${k('«Команды»')} (или «Быстрые команды»), нажмите «+». Назовите команду точно ${k(SC)}.`)}
    ${st(2, `Нажмите «Добавить действие», в поиске введите ${k('словарь')} и выберите действие, которое получает словарь из входных данных. В его поле поставьте переменную ${k('«Входные данные команды»')}.`)}
    ${st(3, `Найдите по слову ${k('событие')} действие «Добавить новое событие». Для каждого поля вставьте переменную ${k('«Словарь»')}, нажмите на неё и впишите ключ:<br>название → ${k('Название')}<br>дата начала → ${k('Начало')}<br>дата окончания → ${k('Конец')}<br>место → ${k('Место')}<br>заметки → ${k('Заметки')}`)}
    ${st(4, `В том же действии выберите свой календарь и оповещение, например за 30 минут. Через команду оно одинаковое для всех встреч.`)}
    ${st(5, `Чтобы возвращаться сюда: добавьте действие ${k('«Открыть URL»')} с адресом<br><span class="txt">webapp://${esc(location.host + location.pathname.replace(/[^/]*$/, ''))}</span><br>Если вместо приложения откроется что-то другое, просто удалите это действие.`)}
    ${st(6, `Нажмите «Проверить». Завтра в календаре должна появиться запись «Проверка Кентрон 3D». При первом запуске разрешите доступ к календарю.`)}
    <p class="m s">Записи в календаре не шифруются. Если изменить или удалить встречу здесь, старую запись в календаре нужно убрать вручную.</p>`, `<a class="btn w" href="${esc(test)}">Проверить</a><button class="btn p w" data-a="on">${S.set.sc ? 'Выключить' : 'Включить'}</button>`, { on: () => { S.set.sc = !S.set.sc; saveSet(); toast(S.set.sc ? 'Новые встречи пойдут сразу в календарь' : 'Отправка через команду выключена'); showMore(); } }, 'tall');
}
function meetCal(l) {
  if (S.set.sc && l.length === 1) return scRun(l[0]).then(() => { if (UI.sel === l[0].id) showObj(l[0]); });
  const ev = l.map(meetEv);
  toCal(icsFile(ev), l.length > 1 ? 'vstrechi.ics' : 'vstrecha.ics', async () => { for (const o of l) { o.cal = calKey(o); await commit(o); } if (UI.sel === l[0].id && l.length === 1) showObj(l[0]); });
}
/* ── Пешая навигация. Город переводится в клетки 1,5 м: дома, вода и заборы закрыты, у остального своя цена шага.
   Путь ищется по свободной земле, а не только по нарисованным дорожкам, поэтому идёт и через дворы. ── */
const N_B = 255, N_F = 254, N_O = 251, N_PASS = 13;                      // дом, забор, моя преграда; 13 — арка или переход под землёй
let NG = null, NVER = 0;
const navDirty = () => { NVER++; NG = null; if (UI.nav && UI.nav.r) setTimeout(() => UI.nav && navCalc(), 0); };
function fenceGaps() {                                               // где дорожки пересекают заборы
  const M = S.map; if (M.gaps) return M.gaps; const g = new Map(), Q = 40, out = [], K = (a, b, f) => { for (let i = Math.floor(Math.min(a[0], b[0]) / Q); i <= Math.floor(Math.max(a[0], b[0]) / Q); i++) for (let j = Math.floor(Math.min(a[1], b[1]) / Q); j <= Math.floor(Math.max(a[1], b[1]) / Q); j++) f(i + ':' + j); };
  for (const r of M.r) if (!r.f && r.c < 6) for (let i = 2; i < r.p.length; i += 2) { const e = [[r.p[i - 2], r.p[i - 1]], [r.p[i], r.p[i + 1]]]; K(e[0], e[1], k => { let l = g.get(k); if (!l) g.set(k, l = []); l.push(e); }); }
  for (const f of M.f || []) for (let i = 2; i < f.length; i += 2) { const a = [f[i - 2], f[i - 1]], b = [f[i], f[i + 1]], vx = b[0] - a[0], vy = b[1] - a[1], seen = new Set(); K(a, b, k => { for (const e of g.get(k) || []) { if (seen.has(e)) continue; seen.add(e); const wx = e[1][0] - e[0][0], wy = e[1][1] - e[0][1], q = vx * wy - vy * wx; if (Math.abs(q) < 1e-6) continue; const px = e[0][0] - a[0], py = e[0][1] - a[1], t = (px * wy - py * wx) / q, u = (px * vy - py * vx) / q; if (t >= 0 && t <= 1 && u >= 0 && u <= 1) out.push([a[0] + vx * t, a[1] + vy * t]); } }); }
  Object.defineProperty(M, 'gaps', { value: out }); return out;
}
function navGrid(x0, y0, x1, y1, yard) {
  if (NG && NG.v === NVER && NG.yard === yard && NG.x0 <= x0 && NG.y0 <= y0 && NG.x1 >= x1 && NG.y1 >= y1) return NG;
  let s = 1.5; while ((x1 - x0) * (y1 - y0) / (s * s) > 5e6) s += .25; const w = Math.ceil((x1 - x0) / s), h = Math.ceil((y1 - y0) / s), c = new Uint8Array(w * h).fill(yard ? 14 : 45), M = S.map;
  const out = r => { let a = 1e9, b = 1e9, d = -1e9, e = -1e9; for (let i = 0; i < r.length; i += 2) { a = Math.min(a, r[i]); d = Math.max(d, r[i]); b = Math.min(b, r[i + 1]); e = Math.max(e, r[i + 1]); } return d < x0 - 20 || a > x1 + 20 || e < y0 - 20 || b > y1 + 20; };
  const poly = (rs, v) => { if (out(rs[0])) return; let lo = 1e9, hi = -1e9; for (let i = 1; i < rs[0].length; i += 2) { lo = Math.min(lo, rs[0][i]); hi = Math.max(hi, rs[0][i]); }
    for (let j = Math.max(0, Math.floor((lo - y0) / s)); j <= Math.min(h - 1, Math.floor((hi - y0) / s)); j++) { const y = y0 + (j + .5) * s, X = []; for (const r of rs) for (let i = 0, n = r.length, k = n - 2; i < n; k = i, i += 2) if ((r[i + 1] > y) !== (r[k + 1] > y)) X.push(r[i] + (y - r[i + 1]) * (r[k] - r[i]) / (r[k + 1] - r[i + 1])); X.sort((a, b) => a - b);
      for (let i = 0; i + 1 < X.length; i += 2) { const a = Math.max(0, Math.ceil((X[i] - x0) / s - .5)), b = Math.min(w - 1, Math.floor((X[i + 1] - x0) / s - .5)); if (b >= a) c.fill(v, j * w + a, j * w + b + 1); } } };
  const seg = (ax, ay, bx, by, hw, f) => { const i0 = Math.max(0, Math.floor((Math.min(ax, bx) - hw - x0) / s)), i1 = Math.min(w - 1, Math.floor((Math.max(ax, bx) + hw - x0) / s)), j0 = Math.max(0, Math.floor((Math.min(ay, by) - hw - y0) / s)), j1 = Math.min(h - 1, Math.floor((Math.max(ay, by) + hw - y0) / s)); if (i1 - i0 > 24 && j1 - j0 > 24) { const mx = (ax + bx) / 2, my = (ay + by) / 2; seg(ax, ay, mx, my, hw, f); seg(mx, my, bx, by, hw, f); return; } for (let j = j0; j <= j1; j++) for (let i = i0; i <= i1; i++) if (segDist(x0 + (i + .5) * s, y0 + (j + .5) * s, ax, ay, bx, by) <= hw) f(j * w + i); };
  const line = (p, hw, f, wide = .75) => { if (!out(p)) for (let i = 2; i < p.length; i += 2) seg(p[i - 2], p[i - 1], p[i], p[i + 1], Math.max(hw, s * wide), f); }, set = v => k => { c[k] = v; }, dot = (x, y, r, f) => seg(x, y, x, y, Math.max(r, s * .75), f);
  for (const g of M.g) poly(g.r, g.k === 3 ? N_B : g.k === 4 ? 11 : g.k === 2 ? 22 : g.k === 1 ? 20 : yard ? 16 : 22);
  const R = M.r.filter(r => !out(r.p)); for (const r of R) if (r.c === 7) line(r.p, r.w / 2, set(N_B)); for (const r of R) if (r.c === 6) line(r.p, 2, set(60));
  for (const r of R) if (r.c < 2 && r.f !== 't') line(r.p, r.w / 2 + 3.5, k => { if (c[k] !== N_B) c[k] = 12; });                    // тротуар вдоль больших улиц
  for (const r of R) if ((r.c === 2 || r.c === 4) && r.f !== 't') line(r.p, r.w / 2, set(r.f === 'x' ? 40 : r.c === 2 ? 12 : yard ? 12 : 22));
  for (const c0 of [1, 0]) for (const r of R) if (r.c === c0 && r.f !== 't') line(r.p, r.w / 2, set(c0 ? 55 : 95));                      // проезжая часть: переходить дорого, поэтому маршрут ищет переход
  for (const r of R) if ((r.c === 3 || r.c === 5) && !r.f) line(r.p, r.c === 3 ? r.w / 2 : 1, set(10)); for (const r of R) if (r.c === 5 && r.f === 'x') line(r.p, 1, set(40));
  for (const r of R) if (r.f === 'z') line(r.p, 1.6, set(11)); for (const [x, y] of M.x || []) if (x > x0 && x < x1 && y > y0 && y < y1) { let hw = 6; const e = R.find(r => r.c < 3 && r.p.some((v, i) => i % 2 === 0 && Math.abs(v - x) < .2 && Math.abs(r.p[i + 1] - y) < .2)); if (e) { hw = e.w / 2 + 1; const i = e.p.findIndex((v, i) => i % 2 === 0 && Math.abs(v - x) < .2 && Math.abs(e.p[i + 1] - y) < .2), a = Math.max(0, i - 2), b = Math.min(e.p.length - 2, i + 2), dx = e.p[b] - e.p[a], dy = e.p[b + 1] - e.p[a + 1], L = Math.hypot(dx, dy) || 1; seg(x - dy / L * hw, y + dx / L * hw, x + dy / L * hw, y - dx / L * hw, Math.max(1.5, s * .75), k => { if (c[k] < N_O) c[k] = 11; }); } }
  for (const b of M.b) if (!b.of && (b.m || 0) < 2.2) poly(b.r, N_B); const fence = k => { if (c[k] !== N_B) c[k] = N_F; };
  for (const f of M.f || []) line(f, 0, fence, .55); const openAt = (x, y, lim) => dot(x, y, 2, k => { if (c[k] === N_F || (lim && c[k] === N_O)) c[k] = 12; }); for (const g of M.n || []) if (g[2]) openAt(g[0], g[1]);
  for (const r of R) if (r.f === 'p') line(r.p, 1.2, set(N_PASS)); for (const [x, y] of fenceGaps()) if (x > x0 && x < x1 && y > y0 && y < y1) openAt(x, y);        // дорожка сквозь забор — значит, там проход
  for (const g of M.n || []) if (!g[2]) dot(g[0], g[1], 2.2, k => { if (c[k] !== N_B) c[k] = N_F; });
  // мои объекты сильнее данных карты: заборы, затем проходы и калитки, затем преграды
  const isLine = o => o.pts && typeOf(o).geom === 'line'; for (const o of S.objs) if (isLine(o) && o.type !== 'pass' && blocks(o)) line(o.pts, 0, k => { if (c[k] !== N_B) c[k] = N_O; }, .8);
  for (const o of S.objs) if (o.type === 'pass' && o.pts) line(o.pts, 1.2, set(N_PASS)); for (const o of S.objs) if (!blocks(o) && /^(gate|door|bar)$/.test(o.type)) openAt(o.xy[0], o.xy[1], true);
  for (const o of S.objs) if (blocks(o) && !isLine(o)) { if (o.pts) poly([o.pts], N_O); else dot(o.xy[0], o.xy[1], (o.wide || 6) / 2, set(N_O)); }
  return NG = { v: NVER, yard, x0, y0, x1: x0 + w * s, y1: y0 + h * s, s, w, h, c };
}
/* Куда вести: вход в здание (мой, потом из карты), иначе ближайшая к организации стена */
function goalsFor(t) {
  const b = t.b; if (!b) return [[t.x, t.y]]; const mine = S.objs.filter(o => o.type === 'door' && o.b === b && !blocks(o)).map(o => [...o.xy]), D = p => Math.hypot(p[0] - t.x, p[1] - t.y), l = (mine.length ? mine : (S.entB.get(b) || []).slice()).sort((a, c) => D(a) - D(c)), whole = Math.hypot(b.c[0] - t.x, b.c[1] - t.y) < .5;
  if (l.length) { const n = l.filter(p => D(p) < 25); return (whole || !n.length ? l : n).slice(0, whole ? 10 : 4); } const e = facade(b, t.x, t.y, 1); return e ? [[e.x, e.y]] : [[t.x, t.y]];
}
function navPath(a, goals, yard = true, fromB) {                          // { pts, d, pass } или { err }
  if (fromB) { const g = goalsFor({ x: a[0], y: a[1], b: fromB }); a = g[0]; }
  const xs = [a[0], ...goals.map(g => g[0])], ys = [a[1], ...goals.map(g => g[1])], L = Math.hypot(Math.max(...xs) - Math.min(...xs), Math.max(...ys) - Math.min(...ys));
  for (const pad of [Math.max(150, L * .35), 900]) for (const soft of pad === 900 ? [false, true] : [false]) { const G = navGrid(Math.max(AREA.x - AREA.hw - 30, Math.min(...xs) - pad), Math.max(AREA.y - AREA.hh - 30, Math.min(...ys) - pad), Math.min(AREA.x + AREA.hw + 30, Math.max(...xs) + pad), Math.min(AREA.y + AREA.hh + 30, Math.max(...ys) + pad), yard), r = navSearch(G, a, goals, soft); if (r) return r; }
  return { err: 1 };
}
function navSearch(G, a, goals, soft) {
  const { c, w, h, s, x0, y0 } = G, N = w * h, shut = k => soft ? c[k] === N_B || c[k] === N_O : c[k] >= N_O, cost = k => c[k] === N_F ? 80 : c[k];
  const snap = (x, y) => { const i = Math.floor((x - x0) / s), j = Math.floor((y - y0) / s); let best = -1, bd = 1e9; for (let r = 0; r < 45; r++) { if (best >= 0 && r * s > bd + s) break; for (let v = -r; v <= r; v++) for (let u = -r; u <= r; u += Math.abs(v) === r ? 1 : 2 * r || 1) { const p = i + u, q = j + v; if (p < 0 || q < 0 || p >= w || q >= h) continue; const k = q * w + p; if (shut(k)) continue; const d = Math.hypot(x0 + (p + .5) * s - x, y0 + (q + .5) * s - y); if (d < bd) { bd = d; best = k; } } } return best; };
  const st = snap(a[0], a[1]), gs = new Map(); for (const g of goals) { const k = snap(g[0], g[1]); if (k >= 0 && !gs.has(k)) gs.set(k, g); } if (st < 0 || !gs.size) return null;
  const gl = [...gs.keys()].map(k => [k % w, Math.floor(k / w)]), H0 = k => { const x = k % w, y = (k / w) | 0; let b = 1e9; for (const g of gl) { const dx = Math.abs(g[0] - x), dy = Math.abs(g[1] - y), d = Math.max(dx, dy) + .41421 * Math.min(dx, dy); if (d < b) b = d; } return b * 10; };
  const D = new Float32Array(N).fill(Infinity), F = new Uint8Array(N), hk = [], hv = [], DX = [1, -1, 0, 0, 1, 1, -1, -1], DY = [0, 0, 1, -1, 1, -1, 1, -1];
  const push = (v, k) => { let i = hk.length; hk.push(k); hv.push(v); while (i) { const p = (i - 1) >> 1; if (hv[p] <= v) break; hv[i] = hv[p]; hk[i] = hk[p]; i = p; } hv[i] = v; hk[i] = k; }, pop = () => { const r = hk[0], v = hv.pop(), k = hk.pop(), n = hk.length; if (n) { let i = 0; for (;;) { let q = 2 * i + 1; if (q >= n) break; if (q + 1 < n && hv[q + 1] < hv[q]) q++; if (hv[q] >= v) break; hv[i] = hv[q]; hk[i] = hk[q]; i = q; } hv[i] = v; hk[i] = k; } return r; };
  const done = new Uint8Array(N); D[st] = 0; push(H0(st), st); let end = -1;
  while (hk.length) { const k = pop(); if (done[k]) continue; done[k] = 1; if (gs.has(k)) { end = k; break; } const x = k % w, y = (k / w) | 0, ck = cost(k);
    for (let i = 0; i < 8; i++) { const u = x + DX[i], v = y + DY[i]; if (u < 0 || v < 0 || u >= w || v >= h) continue; const n = v * w + u; if (done[n] || shut(n)) continue; if (i > 3 && (shut(y * w + u) || shut(v * w + x))) continue; const d = D[k] + (i > 3 ? 1.41421 : 1) * (ck + cost(n)) / 2; if (d < D[n]) { D[n] = d; F[n] = i + 1; push(d + H0(n), n); } } }
  if (end < 0) return null; const cells = []; for (let k = end; ;) { cells.push(k); if (k === st) break; const i = F[k] - 1; k -= DY[i] * w + DX[i]; } cells.reverse();
  // спрямление: срезаем лесенку, если прямая не дороже и ничего не задевает
  const X = k => x0 + (k % w + .5) * s, Y = k => y0 + (Math.floor(k / w) + .5) * s, P = [cells[0]]; let i = 0;
  const flat = (p, q, lim) => { const ax = p % w, ay = (p / w) | 0, bx = q % w, by = (q / w) | 0, L = Math.hypot(bx - ax, by - ay), n = Math.ceil(L * 3); let sum = 0; for (let t = 0; t <= n; t++) { const fx = ax + (bx - ax) * t / n, fy = ay + (by - ay) * t / n, k = Math.round(fy) * w + Math.round(fx); if (shut(k)) return false; sum += cost(k); } return sum / (n + 1) * L <= lim * 1.015 + 1; };
  while (i < cells.length - 1) { let j = i + 1, miss = 0; for (let t = i + 2; t < cells.length && t < i + 260; t++) { if (flat(cells[i], cells[t], D[cells[t]] - D[cells[i]])) { j = t; miss = 0; } else if (++miss > 12) break; } P.push(cells[j]); i = j; }
  const pts = [...(Math.hypot(X(st) - a[0], Y(st) - a[1]) > .5 ? a : []), ...P.flatMap(k => [X(k), Y(k)])], g = gs.get(end); if (Math.hypot(X(end) - g[0], Y(end) - g[1]) > .5) pts.push(g[0], g[1]);
  const pass = []; let run = null; for (const k of cells) { if (c[k] === N_PASS) { if (!run) pass.push(run = [X(k), Y(k), 0]); run[2] += s; } else run = null; }
  return { pts, d: lenOf(pts), pass: pass.filter(p => p[2] > 4), soft: soft && cells.some(k => c[k] === N_F) };
}
/* Подсказки: повороты, арки, названия улиц */
function navSteps(r) {
  const p = r.pts, keep = [0], rdp = (a, b) => { let m = 0, k = -1; for (let i = a + 1; i < b; i++) { const d = segDist(p[2 * i], p[2 * i + 1], p[2 * a], p[2 * a + 1], p[2 * b], p[2 * b + 1]); if (d > m) { m = d; k = i; } } if (m > 4) { rdp(a, k); keep.push(k); rdp(k, b); } }; const n = p.length / 2; rdp(0, n - 1); keep.push(n - 1);
  const at = [0]; for (let i = 1; i < n; i++) at.push(at[i - 1] + Math.hypot(p[2 * i] - p[2 * i - 2], p[2 * i + 1] - p[2 * i - 1])); const out = [];
  const street = (x, y, dx, dy) => { let best = '', bd = 14; for (const q of S.map.r) if (q.n && q.c < 5) for (let i = 2; i < q.p.length; i += 2) { const ax = q.p[i - 2], ay = q.p[i - 1], vx = q.p[i] - ax, vy = q.p[i + 1] - ay; if (Math.abs(ax - x) > 300 || Math.abs(ay - y) > 300) continue; const L = Math.hypot(vx, vy) || 1; if (Math.abs(vx * dx + vy * dy) / L < .9) continue; const d = segDist(x, y, ax, ay, q.p[i], q.p[i + 1]) - q.w / 2; if (d < bd) { bd = d; best = q.n; } } return best; };
  for (let i = 1; i < keep.length - 1; i++) { const [a, b, e] = [keep[i - 1], keep[i], keep[i + 1]], ux = p[2 * b] - p[2 * a], uy = p[2 * b + 1] - p[2 * a + 1], vx = p[2 * e] - p[2 * b], vy = p[2 * e + 1] - p[2 * b + 1], ang = Math.atan2(ux * vy - uy * vx, ux * vx + uy * vy), L = Math.hypot(vx, vy); if (Math.abs(ang) < .65 || L < 5) continue; const nm_ = L > 25 ? street((p[2 * b] + p[2 * e]) / 2, (p[2 * b + 1] + p[2 * e + 1]) / 2, vx / L, vy / L) : ''; out.push({ at: at[b], i: ang > 0 ? 'turnl' : 'turnr', t: (ang > 0 ? 'Налево' : 'Направо') + (nm_ ? ', ' + nm_ : '') }); }
  for (const q of r.pass) { let b = 0, bd = 1e9; for (let i = 1; i < n; i++) { const d = segDist(q[0], q[1], p[2 * i - 2], p[2 * i - 1], p[2 * i], p[2 * i + 1]); if (d < bd) { bd = d; const L = at[i] - at[i - 1] || 1; b = at[i - 1] + clamp(((q[0] - p[2 * i - 2]) * (p[2 * i] - p[2 * i - 2]) + (q[1] - p[2 * i - 1]) * (p[2 * i + 1] - p[2 * i - 1])) / L, 0, L); } } out.push({ at: b, i: 'arch', t: 'Через арку или проход' }); }
  out.sort((a, b) => a.at - b.at); const f = []; for (const e of out) { const l = f[f.length - 1]; if (l && e.at - l.at < 7 && l.i === e.i) continue; f.push(e); } f.push({ at: at[n - 1], i: 'flag', t: 'Вы на месте' }); return f;
}
function navTo(to) {
  close(); UI.route = null; UI.nav = { to, from: null, yard: S.set.yard !== false, live: false }; bars(); refresh(); if (UI.me && inArea(...UI.me)) return navCalc(true); navAsk(); if (!UI.watch) { UI.nav.gps = true; ACT.me(); }
}
const navPick = () => startDraw({ geom: 'point', name: 'Откуда идёте', color: '#1d5fbf' }, null, h => { UI.nav.from = [h.x, h.y]; UI.nav.fromB = h.b; UI.nav.live = false; bars(); navCalc(true); });
function navAsk(no) { UI.nav.r = null; $('#nav').innerHTML = `<div class="nh"><span><b>${esc(UI.nav.to.n)}</b><span class="m s">${no ? 'Нет доступа к геопозиции. Выберите, откуда идёте.' : 'Определяю, где вы…'}</span></span><button class="x2" data-a="navx" aria-label="Закрыть маршрут">${ic('x', 20)}</button></div><button class="btn p" style="width:100%" data-a="navp">Выбрать точку на карте</button>`; }
function navCalc(show) {
  const n = UI.nav; if (!n) return; const src = n.from || (UI.me && UI.me.slice(0, 2)); if (!src) return navAsk(); if (!n.from && !inArea(...src)) { navAsk(); $('#nav .s').textContent = 'Вы за пределами карты. Выберите, откуда идёте.'; return; }
  const r = navPath(src, goalsFor(n.to), n.yard, n.from ? n.fromB : null); n.off = 0; n.t = Date.now(); if (r.err) { n.r = null; n.err = true; navPaint(); buildShapes(); return; } n.err = false; n.r = r; r.steps = navSteps(r); n.done = 0; buildShapes(); navPaint(); if (show) navFit(); else if (n.live) navMove();
}
const navFit = () => fitPts(UI.nav.r.pts);
function fitPts(p) { const c = Math.cos(C.b), s = Math.sin(C.b); let a = 1e9, b = 1e9, d = -1e9, e = -1e9; for (let i = 0; i < p.length; i += 2) { const u = p[i] * c - p[i + 1] * s, v = p[i] * s + p[i + 1] * c; a = Math.min(a, u); d = Math.max(d, u); b = Math.min(b, v); e = Math.max(e, v); } const u = (a + d) / 2, v = (b + e) / 2 - (e - b) * .12; fly({ x: u * c + v * s, y: -u * s + v * c, d: clamp(Math.max((d - a) / (W / H), e - b) * 2.4, 160, 7000) }, 700); }
const eta = m => { const t = Math.max(1, Math.round(m / 75)); return t < 60 ? t + ' мин' : Math.floor(t / 60) + ' ч ' + t % 60 + ' мин'; };
function navPaint() {
  const n = UI.nav, el = $('#nav'), x = `<button class="x2" data-a="navx" aria-label="Закрыть маршрут">${ic('x', 20)}</button>`; if (!n) return;
  if (n.err) { el.innerHTML = `<div class="nh"><span><b>Пройти не получается</b><span class="m s">Путь перекрыт домами или вашими преградами. Проверьте преграды рядом или добавьте «Проход, арка».</span></span>${x}</div><button class="btn" style="width:100%" data-a="navp">Другая точка начала</button>`; return; }
  const r = n.r; if (!r) return; const left = Math.max(0, r.d - (n.done || 0));
  if (n.live) { const st = r.steps.find(e => e.at > (n.done || 0) + 3) || r.steps[r.steps.length - 1], d = st.at - (n.done || 0), fin = left < 15; el.innerHTML = `<div class="nh"><span class="ico" style="background:#1d5fbf">${ic(fin ? 'flag' : st.at - (n.done || 0) > 60 && st.i !== 'flag' ? 'up' : st.i, 24)}</span><span><b>${fin ? 'Вы на месте' : st.i === 'flag' ? 'Прямо до цели, ' + meters(d) : `Через ${meters(Math.max(5, Math.round(d / 5) * 5))}: ${esc(st.t[0].toLowerCase() + st.t.slice(1))}`}</b><span class="m s">${fin ? esc(n.to.n) : `Осталось ${meters(left)}, ${eta(left)}`}</span></span>${x}</div><div class="row"><button class="btn w" data-a="navs">Весь путь</button>${n.free ? '<button class="btn p w" data-a="navf">Ко мне</button>' : ''}</div>`; return; }
  el.innerHTML = `<div class="nh"><span><b>${eta(r.d)} · ${meters(r.d)}</b><span class="m s">${esc(n.to.n)}${n.from ? '' : ', от вас'}</span></span>${x}</div>${r.soft ? '<p class="bad s">Другого пути нет: маршрут пересекает забор, отмеченный на карте. Возможно, там есть калитка.</p>' : ''}<div class="seg"><button data-a="navy" data-v="1" class="${n.yard ? 'on' : ''}">Через дворы</button><button data-a="navy" data-v="" class="${n.yard ? '' : 'on'}">По улицам</button></div><div class="row"><button class="btn" data-a="navp">Откуда</button><button class="btn" data-a="navl">Шаги</button>${n.from ? '' : '<button class="btn p w" data-a="navgo">Начать</button>'}</div>`;
}
function navMove() {                                                     // новое местоположение
  const n = UI.nav; if (!n || n.from) return; if (!n.r && !n.err) return navCalc(true); if (!n.live || !n.r) return; const p = n.r.pts, [x, y, acc] = UI.me; let bd = 1e9, done = 0, L = 0, dir = 0;
  for (let i = 2; i < p.length; i += 2) { const vx = p[i] - p[i - 2], vy = p[i + 1] - p[i - 1], l = Math.hypot(vx, vy) || 1e-6, k = clamp(((x - p[i - 2]) * vx + (y - p[i - 1]) * vy) / (l * l), 0, 1), d = Math.hypot(x - p[i - 2] - vx * k, y - p[i - 1] - vy * k); if (d < bd - .01) { bd = d; done = L + l * k; dir = Math.atan2(vx, vy); } L += l; }
  n.done = done; if (bd > Math.max(25, Math.min(60, acc + 10))) { if (++n.off > 1 && Date.now() - n.t > 6000) return navCalc(); } else n.off = 0; navPaint(); if (!n.free) fly({ x, y, b: dir, d: Math.min(C.d, 320) }, 600, .6);
}
const navFree = () => { const n = UI.nav; if (n && n.live && !n.free) { n.free = true; navPaint(); } };
function navEnd() { const off = UI.nav && UI.nav.gps && UI.watch; UI.nav = null; if (off) ACT.me(); if (WL) { WL.release().catch(() => { }); WL = null; } $('#nav').innerHTML = ''; bars(); buildShapes(); }
let WL = null; const awake = async () => { try { if (navigator.wakeLock && !WL) { WL = await navigator.wakeLock.request('screen'); WL.addEventListener('release', () => { WL = null; }); } } catch (e) { } };      // экран не гаснет, пока идёте
document.addEventListener('visibilitychange', () => { if (!document.hidden && UI.nav && UI.nav.live) awake(); });
Object.assign(ACT, {
  navx: navEnd, navp: navPick, navy: v => { UI.nav.yard = S.set.yard = !!v; saveSet(); navCalc(true); }, navgo: () => { UI.nav.live = true; UI.nav.free = false; awake(); navPaint(); if (UI.me) { fly({ x: UI.me[0], y: UI.me[1], d: 280 }, 500); navMove(); } }, navf: () => { UI.nav.free = false; C.d = Math.min(C.d, 320); navMove(); }, navs: () => { UI.nav.free = true; navPaint(); navFit(); },
  navl: () => { const r = UI.nav.r; let p = 0; UI.list = false; open('Шаги маршрута', r.steps.map(e => { const d = e.at - p; p = e.at; return `<div class="li"><span class="ico" style="background:#1d5fbf">${ic(e.i, 22)}</span><span><b>${esc(e.t)}</b><span class="m s">через ${meters(d)}</span></span></div>`; }).join(''), '', {}, 'half'); }
});

/* Список встреч на день */
async function showDay(d) {
  UI.day = d; UI.list = false; UI.sel = null; highlight(null); const all = S.objs.filter(o => o.type === 'meet' && o.date === d).sort(byTime), live = all.filter(o => o.st !== 'cancel'), t = iso(new Date()), legs = new Map(), run = UI.dayRun = {};
  const calc = o => { const i = live.indexOf(o), a = live[i - 1], w = navPath([a.xy[0], a.xy[1]], goalsFor({ x: o.xy[0], y: o.xy[1], b: o.b }), true, a.b), dir = Math.hypot(a.xy[0] - o.xy[0], a.xy[1] - o.xy[1]), r = w.pts ? w : { d: dir * 1.3, pts: [...a.xy, ...o.xy], rough: true }; legs.set(o, { w: r, m: Math.max(1, Math.round(r.d / 75)), gap: a.time && o.time ? mins(o.time) - endOf(a) : null }); };
  const leg = o => { if (live.indexOf(o) < 1) return ''; const l = legs.get(o); if (!l) return `<p class="leg s m" data-leg="${esc(o.id)}">Считаю путь…</p>`; const bad = l.gap != null && l.gap < l.m; return `<p class="leg s ${bad ? 'bad' : 'm'}">${l.w.d < 20 ? 'В том же месте' : `Пешком ${l.w.rough ? 'примерно ' : ''}${meters(l.w.d)}, ${l.m} мин`}${l.gap == null ? '' : l.gap < 0 ? '. Встречи пересекаются по времени' : bad ? `. Между встречами только ${l.gap} мин` : ''}</p>`; };
  const next = S.objs.filter(o => o.type === 'meet' && o.date > d && o.st !== 'cancel').sort(byTime)[0], timed = live.filter(o => o.time && o.st !== 'done');
  open('Встречи', segList('d') + `<div class="dayn"><button class="btn" data-a="dd" data-v="-1" aria-label="Предыдущий день">${ic('back', 20)}</button><label class="btn w">${d === t ? 'Сегодня' : d === addDays(t, 1) ? 'Завтра' : wday(d)}, ${day(d)}<input type="date" id="dv" value="${d}" aria-label="Выбрать день"></label><button class="btn" data-a="dd" data-v="1" aria-label="Следующий день">${ic('right', 20)}</button></div>${all.map(o => leg(o) + meetRow(o)).join('') || `<p class="m">На этот день встреч нет.</p>${next ? `<button class="btn" data-a="day" data-v="${next.date}">Ближайшая: ${day(next.date)}</button>` : ''}`}`,
    `<button class="btn p w" data-a="nm">${ic('plus', 20)}Встреча</button>${live.length > 1 ? `<button class="btn" data-a="rt" aria-label="Показать маршрут">${ic('route', 20)}Маршрут</button>` : ''}${timed.length ? `<button class="btn" data-a="mc" aria-label="Все встречи дня в календарь">${ic('cal', 20)}</button>` : ''}`, {
    dd: v => showDay(addDays(d, +v)), nm: () => { close(true); startDraw(typeById('meet')); }, mc: () => meetCal(timed),
    rt: () => { for (const o of live.slice(1)) if (!legs.has(o)) calc(o); UI.route = { d, pts: live.slice(1).flatMap(o => legs.get(o).w.pts), stops: live.map(o => [...o.at, !!o.face]) }; if (UI.route.pts.length < 4) UI.route.pts = [...live[0].xy, ...live[0].xy]; close(); refresh(); fitPts(UI.route.pts); }
  }, 'tall');
  UI.onInput = e => { if (e.target.id === 'dv' && e.type === 'change' && e.target.value) showDay(e.target.value); };
  for (const o of live.slice(1)) { await new Promise(r => setTimeout(r, 30)); if (UI.dayRun !== run) return; if (!legs.has(o)) calc(o); const e = body.querySelector(`[data-leg="${CSS.escape(o.id)}"]`); if (e) e.outerHTML = leg(o); }
}
/* Организация из OSM становится моей записью, как только к ней что-то добавляют */
function fromPoi(p) { return { id: uid(), type: 'org', t: Date.now(), p: toLL(p.x, p.y), osm: p.id, title: p.n, addr: p.a || nearAddr(p.x, p.y) || '', cat: p.k || '', phone: p.ph || '', hours: hoursText(p.hr), site: p.w || '', email: p.em || '', floor: String(S.lv[p.id] ?? p.lv ?? '') }; }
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
  UI.list = false; UI.sel = null; highlight(p.b || null, p.fl); buildShapes(); const rows = [], r = (k, v) => v && rows.push(`<dt>${k}</dt><dd>${v}</dd>`);
  r('Адрес', esc(p.a)); r('Телефон', p.ph && telLinks(p.ph) + (p.net ? '<br><span class="m s">общий номер сети</span>' : '')); r('Часы', p.hr && hoursHtml(p.hr)); r('Сайт', p.w && siteLink(p.w)); r('Почта', p.em && `<a href="mailto:${esc(p.em.split(/[;,]/)[0])}">${esc(p.em.split(/[;,]/)[0])}</a>`);
  open(p.n, `<p class="m">${esc([p.o ? '' : p.k || POI[p.c], p.bn && p.bn !== p.n && 'филиал «' + p.bn + '»'].filter(Boolean).join(' · '))}</p><dl>${rows.join('')}</dl>${goBtn}${p.b && !place_ && !p.o ? floorPick(p.b, p.fl) : ''}${place_ ? '' : (p.o ? '<p class="m s">Подробности загружаются только для вашего участка.</p>' : p.ph && p.hr ? '' : `<p class="m s">${p.ph ? 'Часов работы' : p.hr ? 'Телефона' : 'Телефона и часов работы'} в открытых данных нет.</p>`) + findLink(p.n, p.a) + `<h3>Руководитель и контакты</h3><button class="btn" style="margin-bottom:14px" data-a="con">${ic('plus', 20)}Добавить руководителя</button>${S.wait.length ? `<button class="btn" style="margin:0 0 14px" data-a="wc">${ic('list', 20)}Из контактов iPhone</button>` : ''}<h3>Встречи</h3><button class="btn" style="margin-bottom:14px" data-a="meet">${ic('plus', 20)}Назначить встречу</button><p class="m s">Источник: OpenStreetMap${/^\d{4}-\d\d-\d\d$/.test(p.cd || '') ? ', проверено ' + day(p.cd) : ''}. Перед звонком в важном случае сверьте номер.</p>`}`,
    place_ ? '' : `<button class="btn w" data-a="ed">Изменить</button><button class="btn p w" data-a="cam">${ic('plus', 20)}Камера</button>`, { nav: () => navTo({ x: p.x, y: p.y, b: p.b, n: p.n }), con: () => contactForm(null, p), wc: () => showWait({ p }), fl: async v => { if (p.fl === +v && S.lv[p.id] != null) delete S.lv[p.id]; else S.lv[p.id] = +v; try { await setS('lv', S.lv); } catch (e) { return toast('Не удалось сохранить'); } reseat(p.b); showPoi(p); }, meet: async () => { const o = place(fromPoi(p)); if (await commit(o)) { close(true); create(typeById('meet'), { x: p.x, y: p.y, z: 0 }, { org: o.id, title: '' }); } }, ed: () => { close(true); form(place(fromPoi(p)), true); }, cam: async () => { const o = place(fromPoi(p)); if (await commit(o)) { close(true); create(BASE[1], { x: p.x, y: p.y, z: 4 }, { org: o.id, title: 'Камера: ' + p.n }); } } }, 'half');
  if (go) fly({ x: p.px, y: p.py, z: p.z || 0, d: p.b ? clamp(heightOf(p.b) * 3, 220, 700) : 420, ...look(p) }, 800, .28); showChip();
}
function showBuilding(b, h, go, tab) {
  UI.list = false; UI.sel = null; UI.build = b; highlight(b); buildShapes(); const H1 = heightOf(b), own = S.floors[b.id], fl = floorsOf(b);
  const here = S.objs.filter(o => o.p && (inPoly(b.r, ...o.xy) || b.r[0].some((v, i, r) => i % 2 === 0 && segDist(o.xy[0], o.xy[1], v, r[i + 1], r[(i + 2) % r.length], r[(i + 3) % r.length]) < 6)));
  const mineOrg = here.filter(isO), other = here.filter(o => !isO(o) && !(o.type === 'door' && o.b === b)), ps = (S.inB.get(b) || []).map((p, i) => [p, i]).filter(([p]) => !p.own || !mineOrg.includes(p.own)), n = mineOrg.length + ps.length; if (!tab) tab = n ? 'in' : 'about';
  const li = (a, v, i, t, s, ok) => `<button class="li" data-a="${a}" data-v="${esc(v)}">${i}<span><b>${esc(t)}</b><span class="m s">${esc(s)}</span>${ok ? `<span class="s ok">${esc(ok)}</span>` : ''}</span></button>`, st = v => { const o = openNow(v); return o && o.on ? openLabel(v) : ''; };
  const inside = q => { const w = words(q || ''), f = s => w.every(x => s.includes(x)); const L = [...mineOrg.filter(o => f(hay(o))).map(o => ({ f: o.fl, m: 0, n: o.title || '', h: li('obj', o.id, dotIcon({ color: colorOf(o), icon: typeOf(o).icon }, hasMen(o)), o.title || typeOf(o).name, [hasMen(o) && manLine(o), o.cat, splitTel(o.phone)[0]].filter(Boolean).join(' · '), st(o.hours)) })), ...ps.filter(([p]) => f(p.q)).map(([p, i]) => ({ f: p.fl, m: 1, n: p.n, h: li('poi', i, `<span class="ico" style="background:${(CAT[p.g] || CAT.office).c}">${ic((CAT[p.g] || CAT.office).i, 22)}</span>`, p.n, [p.o ? '' : p.k || POI[p.c], splitTel(p.ph)[0]].filter(Boolean).join(' · '), st(p.hr)) }))].sort((a, c) => (a.f ?? 999) - (c.f ?? 999) || a.m - c.m || a.n.localeCompare(c.n, 'ru')), known = L.some(e => e.f != null); let last; return L.map(e => { const k = e.f ?? 'x', t = known && k !== last ? `<h3>${k === 'x' ? 'Этаж не указан' : k < 0 ? 'Подвальный этаж' : k + ' этаж'}</h3>` : ''; last = k; return t + e.h; }).join('') || '<p class="m">Ничего не нашлось.</p>'; };
  const seg = `<div class="seg" role="tablist"><button data-a="tab" data-v="in" role="tab" aria-selected="${tab === 'in'}" class="${tab === 'in' ? 'on' : ''}">В здании${n ? ' · ' + n : ''}</button><button data-a="tab" data-v="about" role="tab" aria-selected="${tab !== 'in'}" class="${tab === 'in' ? '' : 'on'}">О здании</button></div>`;
  open(b.n || b.a || 'Здание', seg + (tab === 'in' ? (n ? (n > 8 ? '<input id="iq" type="search" autocomplete="off" placeholder="Найти в этом здании" aria-label="Найти в этом здании">' : '') + `<div id="ins">${inside()}</div>` : `<p class="m">В открытых данных нет организаций в этом здании.</p>${findLink('организации', b.a || b.n)}`)
    : `<p class="m">${b.n && b.a ? esc(b.a) + ' · ' : ''}${own ? `Этажей: ${own}` : b.e ? `Высота примерная, ~${Math.round(H1)} м` : b.l ? `Этажей: ${b.l}` : `Высота ${Math.round(H1)} м`}</p>
    ${other.length ? '<h3>Мои объекты здесь</h3>' + other.map(o => li('obj', o.id, dotIcon({ color: colorOf(o), icon: typeOf(o).icon }), o.title || typeOf(o).name, orgOf(o) ? orgOf(o).title : typeOf(o).name)).join('') : ''}
    <h3>Подъезды и входы</h3>${doorRows(b).map(e => li(e.a, e.v, e.i, e.t, e.s)).join('')}<button class="btn" style="margin:8px 0 4px" data-a="mark">${ic('plus', 20)}Отметить подъезд или вход</button>
    <label class="f" style="margin-top:12px"><span>Этажность: <b id="fv">${fl}</b></span><input type="range" id="fl" min="1" max="40" value="${clamp(fl, 1, 40)}"></label>`),
    `<button class="btn p w" data-a="here">${ic('plus')}Добавить</button><button class="btn w" data-a="nav">${ic('walk', 20)}Как дойти</button>`, { nav: () => navTo({ x: b.c[0], y: b.c[1], b, n: b.n || b.a || 'Здание' }), here: () => pickType(h), tab: v => showBuilding(b, h, false, v), poi: i => showPoi(S.inB.get(b)[+i]), mark: startMark, door: i => showDoor(doorList()[+i]) }, tab === 'in' && n > 4 ? 'tall half' : 'half');
  const people = (S.bld[b.id] || {}).c || [];
  if (tab !== 'in') body.insertAdjacentHTML('beforeend', `<h3>Владелец и управление</h3>${people.map((c, i) => `<div class="li call"><button class="nm" data-a="be" data-v="${i}" aria-label="Изменить: ${esc(c.n || c.r)}"><b>${esc(c.n || c.r)}</b><span class="m s">${esc(c.n ? c.r : '')}</span>${c.p ? `<span class="s">${esc(c.p)}</span>` : ''}${c.x ? `<span class="s txt">${esc(c.x)}</span>` : ''}</button>${c.p ? callBtns(c.p, c.n || c.r) : ''}</div>${c.e ? `<p class="s" style="margin:6px 0"><a class="lnk" href="mailto:${esc(c.e)}">${esc(c.e)}</a></p>` : ''}`).join('')}<button class="btn" style="margin:10px 0 14px" data-a="be" data-v="-1">${ic('plus', 20)}${people.length ? 'Ещё контакт' : 'Добавить владельца'}</button>`); act.be = i => bldForm(b, h, +i);
  UI.onInput = e => { if (e.target.id === 'iq') { if (e.type === 'input') $('#ins').innerHTML = inside(e.target.value); return; } if (e.target.id !== 'fl') return; $('#fv').textContent = e.target.value; if (e.type === 'change') { S.floors[b.id] = +e.target.value; FV++; setS('floors', S.floors).catch(() => toast('Не удалось сохранить')); for (const k of new Set(b.hid ? S.map.b.filter(p => p.of === b.id).map(cellKey) : [cellKey(b)])) buildCell(k); highlight(b); S.objs.forEach(place); for (const p of S.inB.get(b) || []) seat(p); buildShapes(); } };
  if (go) fly({ x: b.c[0], y: b.c[1], d: Math.max(380, H1 * 7) }, 800, .32);
}

/* Владелец, застройщик, управляющая компания: S.bld[id дома] = { c: [{ id, r, n, p, e, x }] } */
const BROLES = ['Владелец', 'Застройщик', 'Управляющая компания', 'Комендант', 'Охрана'];
function bldForm(b, h, i) {
  const l = (S.bld[b.id] || {}).c || [], c = l[i] || { r: BROLES.find(r => !l.some(x => x.r === r)) || '', n: '', p: '', e: '', x: '' }, back = () => { UI.rq = UI.dirtyForm = false; showBuilding(b, h, false, 'about'); }, f = (k, t, a = '') => `<label class="f"><span>${t}</span><input id="b${k}" value="${esc(c[k])}" autocomplete="off" ${a}></label>`;
  open(b.n || b.a || 'Здание', `<div class="chips">${BROLES.map(x => `<button class="chip${x === c.r ? ' on' : ''}" data-a="role" data-v="${x}">${x}</button>`).join('')}</div>${f('r', 'Кто это')}${f('n', 'Имя или название компании', 'autocapitalize="words"')}${f('p', 'Телефон', 'type="tel" placeholder="+374"')}${f('e', 'Почта', 'type="email" autocapitalize="off"')}<label class="f"><span>Примечание</span><textarea id="bx" style="min-height:64px">${esc(c.x)}</textarea></label>`,
    `<button class="btn" data-a="back">Отмена</button>${l[i] ? `<button class="btn d" data-a="rm" aria-label="Удалить контакт">${ic('trash')}</button>` : ''}<button class="btn p w" data-a="ok">Сохранить</button>`, {
    role: (v, e) => { $('#br').value = v; body.querySelectorAll('.chip.on').forEach(x => x.classList.remove('on')); e.classList.add('on'); UI.dirtyForm = true; }, back: async () => { if (UI.dirtyForm && !await ask('Закрыть без сохранения?', 'Введённые данные пропадут.', 'Закрыть', 'Остаться')) return; back(); },
    rm: async () => { if (await ask('Удалить контакт?', c.n || c.r, 'Удалить') && await save(l.filter(x => x !== c))) { toast('Удалено'); back(); } },
    ok: async () => { const n = { id: c.id || uid() }; for (const k of ['r', 'n', 'p', 'e', 'x']) n[k] = $('#b' + k).value.trim(); if (!n.n && !n.p && !n.e) return toast('Введите имя, телефон или почту'); if (!n.r) n.r = 'Контакт'; if (await save(l[i] ? l.map(x => x === c ? n : x) : [...l, n])) { toast('Контакт сохранён'); back(); } }
  }, 'half');
  const save = async c => { const o = { ...S.bld }; if (c.length) o[b.id] = { c }; else delete o[b.id]; try { await setS('bld', o); } catch (e) { toast('Не удалось сохранить'); return false; } S.bld = o; return true; }; UI.rq = true; UI.dirtyForm = false; UI.onInput = () => { UI.dirtyForm = true; };
}

/* Подъезды и въезды */
function showDoor(d) {
  const [x, y, k, num, shut] = d, b = S.nearB(x, y), title = k === 's' && num ? 'Подъезд ' + num : DOORN[k] + (num ? ' ' + num : ''), h = { x, y, b, z: b ? 1 : 0 };
  UI.list = false; UI.sel = null;
  open(title, `<p class="m">${esc([(b && b.a) || nearAddr(x, y), shut ? 'закрыто для посторонних' : ''].filter(Boolean).join(' · '))}</p><p class="m s">Из открытых данных OpenStreetMap. Если номер неверный или его нет, отметьте точку сами.</p>`,
    `<button class="btn p w" data-a="own">${ic('plus')}${k === 'g' || k === 'l' ? 'Сохранить как своё' : 'Указать номер'}</button><button class="btn w" data-a="nav">${ic('walk', 20)}Как дойти</button>`, {
    nav: () => navTo({ x, y, b, n: title }),
    own: () => { const t = BASE.find(t => t.id === (k === 'l' ? 'bar' : k === 'g' ? 'gate' : 'door')); close(true); create(t, h, t.id === 'door' ? { num, ek: k === 's' ? DOORKINDS[0] : DOORKINDS[2] } : { walk: 'yes' }); } }, 'half');
}
function doorRows(b) {                                               // входы этого дома: мои и из открытых данных
  const on = (x, y) => S.nearB(x, y) === b, own = S.objs.filter(o => o.type === 'door' && o.p && o.b === b);
  const l = own.map(o => ({ n: doorNum(o), t: o.title || 'Вход', s: [o.ek, o.access !== 'Свободный' && o.access].filter(Boolean).join(' · '), a: 'obj', v: o.id, i: dotIcon(BASE.find(t => t.id === 'door')) }));
  doorList().forEach((d, i) => { if (d[2] === 'g' || d[2] === 'l' || !on(d[0], d[1]) || own.some(o => Math.hypot(o.xy[0] - d[0], o.xy[1] - d[1]) < 4)) return; l.push({ n: d[3], t: d[2] === 's' && d[3] ? 'Подъезд ' + d[3] : DOORN[d[2]] + (d[3] ? ' ' + d[3] : ''), s: 'из открытых данных', a: 'door', v: i, i: `<span class="ico" style="background:#7d938a">${ic('door', 22)}</span>` }); });
  return l.sort((a, c) => (parseInt(a.n, 10) || 999) - (parseInt(c.n, 10) || 999));
}
function startMark() {
  close(true); UI.mark = { n: 0 }; S.cat = ''; if (C.d > 260) fly({ d: 240 }, 500); markBar();
}
function markBar() {
  const el = $('#place'); el.hidden = false; bars(); $('#bar').hidden = true;
  el.innerHTML = `<p>Нажимайте на стену дома там, где подъезд или вход.${UI.mark.n ? ' Отмечено: ' + UI.mark.n + '.' : ''}</p><div class="row"><button class="btn p w" data-a="md">Готово</button></div>`;
  act = { md: endMark };
}
function endMark() { UI.mark = null; $('#place').hidden = true; act = {}; bars(); relabel(); }
function markDoor(x, y) {
  const h = spot(x, y); if (!h) return; const b = h.b || S.nearB(h.x, h.y); if (!b) return toast('Нажмите на стену дома или рядом с ней');
  const nums = S.objs.filter(o => o.type === 'door' && o.b === b).map(o => parseInt(o.num, 10)).filter(n => n > 0), kind = UI.mark.kind || DOORKINDS[0];
  $('#place').hidden = true;
  open(b.a || b.n || 'Дом', `<div class="two"><label class="f"><span>Что за вход</span><select id="mk">${DOORKINDS.map(k => `<option${k === kind ? ' selected' : ''}>${k}</option>`).join('')}</select></label><label class="f"><span>Номер</span><input id="mn" inputmode="numeric" autocomplete="off" value="${nums.length ? Math.max(...nums) + 1 : ''}"></label></div>`,
    `<button class="btn" data-a="mc">Отмена</button><button class="btn p w" data-a="ms">Сохранить</button>`, { mc: () => close(), ms: async (v, btn) => {
      if (!UI.mark) return close(); btn.disabled = true; const num = $('#mn').value.trim().slice(0, 6), ek = $('#mk').value, title = doorTitle(ek, num);
      const o = { id: uid(), type: 'door', t: Date.now(), p: toLL(h.x, h.y), addr: b.a || nearAddr(h.x, h.y), num, ek, access: 'Свободный' }; if (title) o.title = title;
      if (!await commit(o)) { btn.disabled = false; return; } S.set.mine = true; UI.mark.n++; UI.mark.kind = ek; close(); relabel();
    } }, 'half');
}

/* Добавление */
function pickType(h) {
  UI.list = false; highlight(null);
  open('Что добавить?', (h ? goBtn : '') + `<div class="types">${allTypes().filter(t => !h || t.geom === 'point').map(t => `<button data-a="t" data-v="${esc(t.id)}">${dotIcon(t)}${esc(t.name)}</button>`).join('')}<button data-a="nt"><span class="ico" style="background:var(--bg);color:var(--ink)">${ic('plus', 22)}</span>Свой тип</button></div>`, '', {
    nav: () => navTo({ x: h.x, y: h.y, b: h.b, n: nearAddr(h.x, h.y) || 'Точка на карте' }), t: v => { const t = allTypes().find(t => t.id === v); close(true); if (h) create(t, h); else startDraw(t); }, nt: () => editType(null, () => pickType(h))
  });
}
function startDraw(t, o, cb) {
  if (UI.nav) $('#nav').hidden = true; UI.draw = { cb, geom: t.geom, color: o ? colorOf(o) : t.color, t, o, pts: [], old: C.p }; UI.sel = null; $('#cross').hidden = false; $('#bar').hidden = true; $('#osm').hidden = true; if (t.geom !== 'point') fly({ p: 0 }, 450); drawBar(); buildShapes();
}
function drawBar() {
  const d = UI.draw, n = d.pts.length / 2, need = d.geom === 'poly' ? 3 : 2, el = $('#place'); el.hidden = false;
  const info = d.geom === 'point' ? `${d.o ? 'Новое место' : esc(d.t.name)}: подведите перекрестие к нужной точке.` : n < need ? `${esc(d.t.name)}: нажимайте на карту, чтобы ставить точки. Нужно не меньше ${need}, стоит ${n}.` : d.geom === 'poly' ? `Точек: ${n}, площадь ${Math.round(Math.abs(area(d.pts))).toLocaleString('ru')} м²` : `Точек: ${n}, длина ${meters(lenOf(d.pts))}`;
  el.innerHTML = `<p>${info}</p><div class="row"><button class="btn" data-a="dc">Отмена</button>${d.geom === 'point' ? '<button class="btn p w" data-a="dok">Поставить здесь</button>' : `<button class="btn" data-a="du" aria-label="Убрать последнюю точку">${ic('undo')}</button><button class="btn w" data-a="dp">Точка</button><button class="btn p" data-a="dok">Готово</button>`}</div>`;
  act = { dc: endDraw, du: () => { d.pts.splice(-2); drawBar(); buildShapes(); }, dp: () => { const g = groundAt(W / 2, H / 2); if (g) addPt(g); },
    dok: async () => {
      if (d.geom === 'point') { const h = spot(W / 2, H / 2); if (!h) return; endDraw(); if (d.cb) return d.cb(h); if (d.o) { d.o.p = toLL(h.x, h.y); d.o.addr = nearAddr(h.x, h.y) || d.o.addr; await commit(d.o); showObj(d.o, true); } else create(d.t, h); }
      else { if (n < need) return toast(`Поставьте не меньше ${need} точек`); const g = []; for (let i = 0; i < d.pts.length; i += 2) g.push(toLL(d.pts[i], d.pts[i + 1])); endDraw(); if (d.o) { d.o.g = g; await commit(d.o); showObj(d.o, true); } else form(place({ id: uid(), type: d.t.id, t: Date.now(), g }), true); }
    } };
}
function addPt(g) { UI.draw.pts.push(Math.round(g[0] * 10) / 10, Math.round(g[1] * 10) / 10); drawBar(); buildShapes(); }
function endDraw() { const d = UI.draw; UI.draw = null; $('#place').hidden = true; $('#cross').hidden = true; bars(); $('#osm').hidden = false; act = {}; if (d.geom !== 'point') fly({ p: d.old }, 450); buildShapes(); }
function create(t, h, more) {
  const o = { id: uid(), type: t.id, t: Date.now(), p: toLL(h.x, h.y), addr: nearAddr(h.x, h.y), ...more };
  if (h.b && (t.id === 'org' || t.org || t.id === 'meet') && h.z > .3 && h.z < heightOf(h.b) - .3) o.floor = String(clamp(Math.floor(h.z / floorH(h.b)) + 1, 1, floorsOf(h.b)));      // нажали на стену — этаж известен
  if (t.id === 'camera') Object.assign(o, { dir: Math.round(((C.b * 180 / Math.PI) % 360 + 360) % 360), fov: 70, range: 40, height: h.z > 1 ? Math.round(Math.min(h.z, 100)) : 4, status: 'Работает' });
  if (t.id === 'meet') { const d = new Date(Date.now() + 36e5); Object.assign(o, { date: UI.day && UI.day > iso(new Date()) ? UI.day : iso(d), time: String(d.getHours()).padStart(2, '0') + ':00', dur: 60, rem: 30, st: 'plan' }); }
  if (t.id === 'event' || t.id === 'note') { const d = new Date(); o.date = `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, '0')}-${String(d.getDate()).padStart(2, '0')}`; }
  form(place(o), true);
}
async function commit(o) { try { await putObj(o); } catch (e) { toast('Не удалось сохранить: проверьте свободное место'); return false; } place(o); if (!S.objs.includes(o)) { S.objs = S.objs.filter(q => q.id !== o.id); S.objs.push(o); } linkOsm(); navDirty(); if (isO(o)) { for (const m of meetsOf(o)) place(m); if (o.b) reseat(o.b); } refresh(); return true; }

/* Форма объекта */
function form(o, isNew) {
  const t = typeOf(o), has = k => (t.f || []).includes(k) || (k === 'walk' && S.types.includes(t)); UI.list = false; UI.draft = o; UI.sel = null; UI.dirtyForm = !!isNew; o.addP = o.addP || []; o.delP = o.delP || []; highlight(null);
  const inp = (k, l, a = '') => `<label class="f"><span>${l}</span><input data-k="${k}" value="${esc(o[k])}" autocomplete="off" ${a}></label>`, rng = (k, l, u, a) => `<label class="f"><span>${l}: <b data-o="${k}">${o[k]}</b>${u}</span><input type="range" data-k="${k}" data-n value="${o[k]}" ${a}></label>`;
  const sel = (k, l, v) => `<label class="f"><span>${l}</span><select data-k="${k}">${v.map(x => `<option${x === (o[k] || v[0]) ? ' selected' : ''}>${x}</option>`).join('')}</select></label>`;
  let h = inp('title', t.id === 'org' ? 'Название организации' : t.id === 'meet' ? 'О чём встреча' : 'Название', `placeholder="${esc(t.name)}"`);
  if (has('floor')) h += o.b ? `<div id="ff">${floorPick(o.b, o.fl)}</div>` : inp('floor', 'Этаж');
  if (has('cam')) h += `` + rng('dir', 'Направление', '°', 'min="0" max="359"') + `<button class="btn" data-a="aim" style="margin:-4px 0 14px">${ic('north', 20)}Как смотрит карта</button><div class="two">${rng('fov', 'Угол', '°', 'min="10" max="360" step="5"')}${rng('range', 'Дальность', ' м', 'min="5" max="200" step="5"')}</div>` + rng('height', 'Высота установки', ' м', 'min="1" max="100"') + sel('status', 'Состояние', ['Работает', 'Не работает', 'Неизвестно']) + inp('owner', 'Кому принадлежит') + inp('keep', 'Сколько дней хранятся записи', 'inputmode="numeric" placeholder="Например, 14"');
  if (has('meet')) { const so = (k, l, v) => `<label class="f"><span>${l}</span><select data-k="${k}" data-n>${v.map(([x, n]) => `<option value="${x}"${x === (o[k] ?? v[0][0]) ? ' selected' : ''}>${n}</option>`).join('')}</select></label>`; h += `<div class="two">${inp('date', 'Дата', 'type="date"')}${inp('time', 'Время', 'type="time"')}</div><div class="two">${so('dur', 'Длительность', [[15, '15 минут'], [30, '30 минут'], [45, '45 минут'], [60, '1 час'], [90, '1,5 часа'], [120, '2 часа'], [180, '3 часа']])}${so('rem', 'Напомнить', REM)}</div>`; }
  if (has('link')) h += `<span class="lab">Организация</span><div id="lk"></div>`;
  if (has('cat')) h += inp('cat', 'Вид деятельности', 'placeholder="Банк, кафе, клиника…"');
  if (has('date') && !has('meet')) h += has('time') ? `<div class="two">${inp('date', 'Дата', 'type="date"')}${inp('time', 'Время', 'type="time"')}</div>` : inp('date', 'Дата', 'type="date"');
  if (has('door')) h += `<div class="two">${sel('ek', 'Что за вход', DOORKINDS)}${inp('num', 'Номер подъезда', 'inputmode="numeric"')}</div>`;
  if (has('access')) h += sel('access', 'Доступ', ['Свободный', 'По пропуску', 'Закрыт']);
  if (has('walk')) h += `<label class="f"><span>Пешеход здесь</span><select data-k="walk"><option value="yes"${blocks(o) ? '' : ' selected'}>Пройдёт</option><option value="no"${blocks(o) ? ' selected' : ''}>Не пройдёт, маршрут идёт в обход</option></select></label>${t.geom === 'point' ? `<div id="wd"${blocks(o) ? '' : ' hidden'}>${(o.wide = o.wide || 6, rng('wide', 'Ширина перекрытия', ' м', 'min="2" max="30"'))}</div>` : ''}`;
  if (t.id === 'pass') h += '<p class="m s">Маршрут сможет пройти по этой линии, даже если на карте здесь дом или забор.</p>';
  if (has('places')) h += inp('places', 'Количество мест', 'inputmode="numeric"');
  if (has('color')) h += `<span class="lab">Цвет</span><div class="sw">${COLORS.map(c => `<button data-a="col" data-v="${c}" class="${colorOf(o) === c ? 'on' : ''}" style="background:${c}" aria-label="Цвет ${c}"></button>`).join('')}</div>`;
  h += `<label class="f"><span>Описание</span><textarea data-k="desc">${esc(o.desc)}</textarea></label>` + inp('addr', 'Адрес');
  if (has('phone')) h += inp('phone', 'Телефон', 'type="tel"'); if (has('email')) h += inp('email', 'Почта', 'type="email" autocapitalize="off"'); if (has('site')) h += inp('site', 'Сайт', 'type="url" autocapitalize="off"'); if (has('hours')) h += inp('hours', 'Часы работы', 'placeholder="Пн–Пт 09:00–18:00; Сб 10:00–15:00"'); 
  if (has('contacts')) h += `<span class="lab">${t.id === 'camera' ? 'Кому ещё звонить по этой камере' : t.id === 'meet' ? 'С кем встреча' : 'Руководитель и контактные лица'}</span><div id="cons"></div><button class="btn" data-a="con" style="margin-bottom:14px">${ic('plus', 20)}${t.id === 'org' || t.org ? 'Контакт' : 'Человек'}</button>`;
  h += `<label class="f"><span>Метки через запятую</span><input data-k="tags" value="${esc((o.tags || []).join(', '))}" autocomplete="off" autocapitalize="off" placeholder="важное, проверить"></label><span class="lab">Фото</span><div class="ph" id="ph"></div>`;
  const cons = () => { if ($('#cons')) $('#cons').innerHTML = (o.contacts || []).map((c, i) => `<div class="con"><input data-c="${i}.n" placeholder="Имя" aria-label="Имя" value="${esc(c.n)}"><input data-c="${i}.r" placeholder="Должность" aria-label="Должность" value="${esc(c.r)}"><div class="row" style="flex-wrap:nowrap"><input data-c="${i}.p" type="tel" placeholder="Телефон" aria-label="Телефон" value="${esc(c.p)}"><button class="btn d" data-a="uncon" data-v="${i}" aria-label="Убрать контакт">${ic('trash', 20)}</button></div></div>`).join(''); };
  // связь с организацией: сначала ближайшие, потом поиск по всем
  const lk = q => {
    if (!$('#lk')) return; const g = UI.linkPoi ? { title: UI.linkPoi.n, contacts: [], phone: UI.linkPoi.ph } : orgOf(o);
    if (g) { $('#lk').innerHTML = `<div class="con" style="padding-bottom:10px"><div style="display:flex;align-items:center;gap:10px">${dotIcon(BASE[0])}<b style="flex:1;overflow-wrap:anywhere">${esc(g.title || 'Без названия')}</b><button class="btn d" data-a="unlink" aria-label="Убрать связь">${ic('x', 20)}</button></div>${(g.contacts || []).length ? `<label class="f" style="margin:10px 0 0"><span>Кому звонить</span><select id="lc"><option value="">Любой контакт организации</option>${g.contacts.map(c => `<option value="${esc(c.id)}"${c.id === o.con ? ' selected' : ''}>${esc([c.n, c.r].filter(Boolean).join(', '))}</option>`).join('')}</select></label>` : `<p class="m s" style="margin:8px 0 0">${g.phone ? 'Телефон организации: ' + esc(splitTel(g.phone)[0] || g.phone) : 'У организации пока нет телефона и контактов.'}</p>`}</div>`; return; }
    if (q === undefined) $('#lk').innerHTML = '<input id="lq" type="search" autocomplete="off" placeholder="Найти организацию по названию" aria-label="Найти организацию"><div id="lr" style="margin-bottom:14px"></div>'; const w = words(q || ''), f = s => w.every(x => s.includes(x)), D = (x, y) => Math.hypot(x - o.xy[0], y - o.xy[1]);
    const l = [...S.objs.filter(x => isO(x) && x.id !== o.id && (w.length ? f((x.title || '').toLowerCase()) : D(...x.xy) < 80)).map(x => ({ v: 'm' + x.id, n: x.title || 'Без названия', s: x.addr, d: D(...x.xy) - 1e4 })), ...S.map.p.map((p, i) => [p, i]).filter(([p]) => !p.own && !p.s && p.id && (w.length ? f(p.q) : D(p.x, p.y) < 80)).map(([p, i]) => ({ v: 'p' + i, n: p.n, s: [p.k, p.a].filter(Boolean).join(' · '), d: D(p.x, p.y) }))].sort((a, b) => a.d - b.d).slice(0, w.length ? 8 : 4);
    $('#lr').innerHTML = l.map(x => `<button class="li" data-a="link" data-v="${esc(x.v)}"><span><b>${esc(x.n)}</b><span class="m s">${esc(x.s)}</span></span></button>`).join('') || (w.length ? '<p class="m s" style="margin:8px 0 0">Ничего не нашлось. Добавьте организацию на карту и свяжите её потом.</p>' : '');
  };
  UI.linkPoi = null; let old = []; const ph = () => { if (UI.draft === o && $('#ph')) $('#ph').innerHTML = old.filter(p => !o.delP.includes(p.id)).map(p => `<div><img src="${p.u}" alt=""><button class="rm" data-a="rmo" data-v="${esc(p.id)}" aria-label="Убрать фото"><i>${ic('x')}</i></button></div>`).join('') + o.addP.map((p, i) => `<div><img src="${p.u}" alt=""><button class="rm" data-a="rmn" data-v="${i}" aria-label="Убрать фото"><i>${ic('x')}</i></button></div>`).join('') + `<label class="add">${ic('photo')}Добавить<input type="file" id="pf" accept="image/*" multiple></label>`; };
  open(isNew ? 'Новый объект: ' + t.name.toLowerCase() : 'Изменить: ' + t.name.toLowerCase(), h, `<button class="btn" data-a="close">Отмена</button><button class="btn p w" data-a="save">Сохранить</button>`, {
    fl: v => { UI.dirtyForm = true; o.floor = o.fl === +v ? '' : v; place(o); $('#ff').innerHTML = floorPick(o.b, o.fl); showChip(); highlight(o.b, o.fl); buildShapes(); },
    aim: () => { o.dir = Math.round(((C.b * 180 / Math.PI) % 360 + 360) % 360); $('[data-k=dir]').value = o.dir; $('[data-o=dir]').textContent = o.dir; buildShapes(); },
    col: (v, b) => { o.color = v; body.querySelectorAll('.sw .on').forEach(x => x.classList.remove('on')); b.classList.add('on'); buildShapes(); },
    link: v => { UI.dirtyForm = true; delete o.con; if (v[0] === 'm') o.org = v.slice(1); else UI.linkPoi = S.map.p[+v.slice(1)]; lk(); }, unlink: () => { UI.dirtyForm = true; UI.linkPoi = null; delete o.org; delete o.con; lk(); },
    con: () => { (o.contacts = o.contacts || []).push({ id: uid(), n: '', r: (t.id === 'org' || t.org) && !o.contacts.length ? ROLES[0] : '', p: '' }); cons(); }, uncon: v => { o.contacts.splice(+v, 1); cons(); }, rmo: v => { o.delP.push(v); ph(); }, rmn: v => { o.addP.splice(+v, 1); ph(); },
    save: async (v, b) => {
      if (t.id === 'meet' && !o.date) return toast('Укажите дату встречи'); b.disabled = true; if (UI.linkPoi) { const g = place(fromPoi(UI.linkPoi)); if (!await commit(g)) { b.disabled = false; return; } o.org = g.id; UI.linkPoi = null; } o.contacts = (o.contacts || []).filter(c => c.n || c.p); if (!o.contacts.length) delete o.contacts; if (has('cam')) { o.status = o.status || 'Работает'; const k = parseInt(o.keep, 10); if (k > 0 && k < 3700) o.keep = k; else delete o.keep; } if (has('access')) o.access = o.access || 'Свободный'; if (has('door')) { o.ek = o.ek || DOORKINDS[0]; if (!o.title || /^(Подъезд|Вход|Вход в офисы)( \S+)?$/.test(o.title)) o.title = doorTitle(o.ek, o.num || ''); if (!o.title) delete o.title; }
      try { for (const p of o.addP) await putPhoto({ id: uid(), obj: o.id, b: p.b }); for (const id of o.delP) await DB.run('photos', 'readwrite', s => s.delete(id)); } catch (e) { b.disabled = false; return toast('Фото не сохранились: проверьте свободное место'); }
      o.ph = (await photosOf(o.id)).length; o.addP = []; o.delP = []; if (!await commit(o)) { b.disabled = false; return; }
      UI.dirtyForm = false; UI.draft = null; freeUrls(); if (!pass(o)) toast('Сохранено, но скрыто фильтром'); else toast('Сохранено'); showObj(o, true); if (isNew && t.id === 'meet' && o.time && S.set.sc) scRun(o).then(() => UI.sel === o.id && showObj(o));
    }
  }, has('cam') ? 'half' : '');
  cons(); lk(); ph(); if (has('floor') && o.b) { highlight(o.b, o.fl); showChip(); } if (o.ph) photosOf(o.id).then(p => { old = p.map(q => ({ id: q.id, u: purl(q.b) })); ph(); });
  UI.onInput = async e => {
    const el = e.target; if (el.id === 'lq') return e.type === 'input' ? lk(el.value) : undefined; UI.dirtyForm = true; if (el.id === 'lc') { if (el.value) o.con = el.value; else delete o.con; return; } if (el.id === 'pf') { if (e.type !== 'change') return; const fs = [...el.files]; for (const f of fs) { try { const b = await shrink(f); o.addP.push({ b, u: purl(b) }); } catch (x) { toast('Этот файл не открывается как фото'); } } return ph(); }
    if (el.dataset.c) { const [i, k] = el.dataset.c.split('.'); o.contacts[+i][k] = el.value.trim(); return; } const k = el.dataset.k; if (!k) return;
    if (k === 'tags') o.tags = [...new Set(el.value.split(',').map(s => s.trim().replace(/^#/, '')).filter(Boolean))]; else o[k] = 'n' in el.dataset ? +el.value : el.value.trim();
    if (k === 'walk') { if ($('#wd')) $('#wd').hidden = el.value !== 'no'; buildShapes(); }
    const l = body.querySelector(`[data-o=${k}]`); if (l) l.textContent = el.value; if ('n' in el.dataset) { place(o); buildShapes(); }
  };
  buildShapes(); fly({ x: o.xy[0], y: o.xy[1], z: o.z, d: has('cam') ? 380 : C.d }, 500, has('cam') ? .22 : .12);
}

/* Свои типы */
function editType(t, back) {
  const n = t ? { ...t } : { id: 'c' + uid(), name: '', icon: 'star', color: COLORS[4], geom: 'point', org: true, f: ['date'] }; if (n.org === undefined) n.org = false;
  open(t ? 'Изменить тип' : 'Свой тип', `<label class="f"><span>Название</span><input id="tn" value="${esc(n.name)}" placeholder="Например: банкомат" autocomplete="off"></label><span class="lab">Цвет</span><div class="sw" id="tc">${COLORS.map(c => `<button data-a="c" data-v="${c}" class="${n.color === c ? 'on' : ''}" style="background:${c}" aria-label="Цвет ${c}"></button>`).join('')}</div><span class="lab">Значок</span><div class="sw k" id="ti">${ICONS.map(i => `<button data-a="i" data-v="${i}" class="${n.icon === i ? 'on' : ''}" aria-label="Значок ${i}">${ic(i)}</button>`).join('')}</div><button class="tg${n.org ? ' on' : ''}" data-a="og" role="switch" aria-checked="${!!n.org}">С данными организации<i></i></button><p class="m s" style="margin-top:8px">Телефон, почта, сайт, часы работы, этаж, руководитель и контакты, камеры, встречи.</p>`,
    `${t ? `<button class="btn d" data-a="rm" aria-label="Удалить тип">${ic('trash')}</button>` : ''}<button class="btn p w" data-a="ok">Сохранить тип</button>`, {
    og: (v, b) => { n.org = !n.org; b.classList.toggle('on', n.org); b.setAttribute('aria-checked', n.org); }, c: (v, b) => { n.color = v; $('#tc .on').classList.remove('on'); b.classList.add('on'); }, i: (v, b) => { n.icon = v; $('#ti .on').classList.remove('on'); b.classList.add('on'); },
    ok: async () => { n.name = $('#tn').value.trim(); if (!n.name) return toast('Введите название типа'); n.many = n.name; S.types = t ? S.types.map(x => x.id === t.id ? TF(n) : x) : [...S.types, TF(n)]; await setS('types', S.types); settle(); refresh(); back(); },
    rm: async () => { if (S.objs.some(o => o.type === t.id)) return toast('Сначала удалите объекты этого типа'); S.types = S.types.filter(x => x.id !== t.id); await setS('types', S.types); refresh(); back(); }
  });
}

/* Настройки и резервная копия */
async function showMore() {
  UI.list = false; const sw = (k, l) => `<button class="tg${S.set[k] ? ' on' : ''}" data-a="sw" data-v="${k}" role="switch" aria-checked="${!!S.set[k]}">${l}<i></i></button>`;
  let ready = false; try { ready = !!(await caches.match('app.js')); } catch (e) { }
  open('Настройки', `<div class="seg">${[['auto', 'Как в системе'], ['light', 'День'], ['dark', 'Ночь']].map(([k, l]) => `<button data-a="th" data-v="${k}" class="${S.set.theme === k ? 'on' : ''}">${l}</button>`).join('')}</div>
    ${sw('mine', 'Мои объекты на карте')}${sw('labels', 'Подписи улиц и зданий')}${sw('poi', 'Места из OpenStreetMap')}${sw('vis', 'Обзор камер с учётом зданий')}${sw('shadow', 'Тени зданий')}
    <h3>Календарь</h3><p class="m s">${S.set.sc ? 'Новые встречи сразу отправляются в календарь через команду «' + SC + '».' : 'Можно настроить, чтобы новая встреча сразу попадала в календарь, без Safari.'}</p><button class="btn" data-a="calset">${ic('cal', 20)}${S.set.sc ? 'Настройка команды' : 'Настроить'}</button>
    <h3>Защита</h3>${!CR ? '<p class="m s">Шифрование здесь недоступно.</p>' : !LOCK ? `<p class="m s">Сейчас данные не зашифрованы. PIN-код закроет объекты, контакты, фото, журнал и резервные копии.</p><button class="btn p" data-a="pinon">${ic('lock', 20)}Включить PIN-код</button>` : `<p class="m s">Данные зашифрованы.</p><button class="tg${LOCK.bio ? ' on' : ''}" data-a="bio" role="switch" aria-checked="${!!LOCK.bio}">Вход по Face ID<i></i></button><span class="lab" style="margin-top:12px">Блокировать после сворачивания</span><div class="seg">${[[0, 'Сразу'], [60, '1 мин'], [300, '5 мин']].map(([k, l]) => `<button data-a="auto" data-v="${k}" class="${LOCK.auto === k ? 'on' : ''}">${l}</button>`).join('')}</div><div class="row"><button class="btn w" data-a="lockn">Заблокировать</button><button class="btn w" data-a="pinch">Сменить PIN</button><button class="btn w" data-a="code">Запасной код</button><button class="btn d w" data-a="pinoff">Отключить PIN</button></div>`}
    <h3>Контакты iPhone</h3><p class="m s">Перенесёт контакты, у которых указана компания. В «Контактах» откройте «Списки», удерживайте «Все контакты», нажмите «Экспортировать» и сохраните в «Файлы». Потом выберите этот файл здесь. Данные остаются на телефоне.</p><label class="btn">${ic('plus', 20)}Загрузить контакты<input type="file" id="vcf" accept=".vcf,text/vcard,text/x-vcard"></label>${S.wait.length ? `<button class="li" data-a="wait"><span><b>Без места на карте</b><span class="m s">Компаний: ${S.wait.length}</span></span>${ic('right', 20)}</button>` : ''}
    <h3>Резервная копия</h3><p class="m s">Объекты и фото хранятся только на этом iPhone. Если удалить приложение, они пропадут, поэтому сохраняйте копию в Файлы или iCloud. ${LOCK ? 'Копия зашифрована: на другом телефоне её откроет запасной код.' : 'Копия без PIN-кода не шифруется.'}</p><div class="row"><button class="btn p w" data-a="exp">Сохранить</button><label class="btn w">Загрузить<input type="file" id="imp" accept=".json,application/json"></label></div>
    ${S.types.length ? '<h3>Свои типы</h3>' + S.types.map(t => `<button class="li" data-a="et" data-v="${esc(t.id)}">${dotIcon(t)}<span><b>${esc(t.name)}</b></span>${ic('right', 20)}</button>`).join('') : ''}
    <h3>Карта</h3><p class="m s">Скачана ${new Date(S.map.date).toLocaleDateString('ru')}. Зданий: ${S.map.b.length.toLocaleString('ru')}, из них с известной высотой ${S.map.b.filter(b => !b.e).length.toLocaleString('ru')}. ${ready ? 'Приложение готово к работе без интернета.' : 'Приложение ещё не сохранилось для работы без интернета: откройте его один раз с сетью.'}</p><button class="btn" data-a="upd">Обновить карту</button>
    <h3>Управление</h3><p class="m s">Один палец двигает карту. Двумя пальцами: развести — приблизить, заметно повернуть — вращать карту. Наклон меняет только кнопка 2D/3D. Нажмите на здание, чтобы открыть его. Удерживайте палец, чтобы добавить объект.</p><p class="m s">Данные карты © участники OpenStreetMap, лицензия ODbL.</p>`, '', {
    sw: async v => { S.set[v] = !S.set[v]; saveSet(); refresh(); const y = body.scrollTop; await showMore(); body.scrollTop = y; }, th: v => { S.set.theme = v; saveSet(); theme(); showMore(); }, et: v => editType(S.types.find(t => t.id === v), showMore), exp: exportAll, wait: () => showWait(), calset: showCal, pinon: () => setupPin().then(showMore), lockn: lockNow, auto: async v => { LOCK.auto = +v; await DB.set('lock', LOCK); showMore(); },
    bio: async () => { if (LOCK.bio) { delete LOCK.bio; await DB.set('lock', LOCK); toast('Face ID отключён'); } else await bioSetup(); showMore(); },
    pinch: async () => { const raw = await askPin('Введите текущий PIN-код'); if (raw) { const p = await newPin(); if (p) { await wrapPin(LOCK, raw, p); await DB.set('lock', LOCK); toast('PIN-код изменён'); } } lockHide(); },
    code: async () => { const raw = await askPin('Введите PIN-код'); if (raw) { const L = { ...LOCK }, c = await wrapCode(L, raw); if (await showCode(c, true)) { LOCK = L; await DB.set('lock', LOCK); toast('Запасной код заменён'); } } lockHide(); },
    pinoff: async () => { const raw = await askPin('Введите PIN-код'); lockHide(); if (raw && await ask('Отключить PIN-код?', 'Данные на телефоне и новые резервные копии перестанут шифроваться.', 'Отключить')) { LOCK.off = 1; await DB.set('lock', LOCK); await finishOff(); toast('PIN-код отключён'); showMore(); } },
    upd: async () => { if (!navigator.onLine) return toast('Нужен интернет'); if (await ask('Обновить карту?', 'Скачается свежая карта. Ваши объекты останутся на месте.', 'Обновить')) { close(); intro(true); } }
  }, 'tall');
  UI.onInput = e => { if (e.target.id === 'imp' && e.type === 'change' && e.target.files[0]) importAll(e.target.files[0]); if (e.target.id === 'vcf' && e.type === 'change' && e.target.files[0]) importVcf(e.target.files[0]); };
}
const b64 = b => new Promise(r => { const f = new FileReader(); f.onload = () => r(f.result.split(',')[1]); f.readAsDataURL(new Blob([b])); });
const unb64 = v => Uint8Array.from(atob(v), c => c.charCodeAt(0));
async function exportAll() {
  const photos = []; for (const r of await DB.run('photos', 'readonly', s => s.getAll())) { const p = await readPhoto(r); photos.push({ id: p.id, obj: p.obj, b: await b64(p.b) }); }
  let txt = JSON.stringify({ app: 'kentron3d', v: 1, types: S.types, floors: S.floors, lv: S.lv, bld: S.bld, wait: S.wait, objs: S.objs.map(plain), photos });
  if (secret()) { const e = await seal(MK, te.encode(txt), 'backup'), L = LOCK; txt = JSON.stringify({ app: 'kentron3d', v: 2, iv: await b64(e.iv), ct: await b64(e.ct), rs: await b64(L.rs), rit: L.rit, riv: await b64(L.rec.iv), rct: await b64(L.rec.ct) }); }
  await giveFile(new File([txt], `kentron3d-${iso(new Date())}.json`, { type: 'application/json' }));
}
async function openBackup(d) {                                       // зашифрованная копия: своим ключом или запасным кодом того телефона, где её сделали
  const e = { iv: unb64(d.iv), ct: unb64(d.ct) }; if (MK) try { return JSON.parse(td.decode(await unseal(MK, e, 'backup'))); } catch (x) { }
  for (let bad = false; ; bad = true) { const c = await askText('Копия зашифрована', bad ? 'Код не подошёл. Проверьте его и введите ещё раз.' : 'Введите запасной код, который был показан при включении PIN-кода.', 'XXXX-XXXX-XXXX-XXXX-XXXX'); if (c == null) return null; try { const raw = await unseal(await passKey(normCode(c), unb64(d.rs), clamp(+d.rit || 1, 1, 5e6)), { iv: unb64(d.riv), ct: unb64(d.rct) }, 'code'); return JSON.parse(td.decode(await unseal(await mainKey(raw), e, 'backup'))); } catch (x) { } }
}
const askText = (title, text, ph) => new Promise(r => { const d = $('#dlg'); d.innerHTML = `<div role="dialog"><h2>${esc(title)}</h2><p class="m">${esc(text)}</p><input id="at" autocomplete="off" autocapitalize="characters" spellcheck="false" placeholder="${esc(ph)}" aria-label="${esc(title)}"><div class="row" style="margin-top:12px"><button class="btn w" data-r="0">Отмена</button><button class="btn p w" data-r="1">Открыть</button></div></div>`; d.hidden = false; d.onclick = e => { const b = e.target.closest('[data-r]'); if (b) { const v = $('#at').value; d.hidden = true; r(b.dataset.r === '1' ? v : null); } }; });
async function giveFile(f) {
  if (navigator.canShare && navigator.canShare({ files: [f] })) { try { await navigator.share({ files: [f] }); return; } catch (e) { if (e.name === 'AbortError') return; } }
  const a = document.createElement('a'); a.href = URL.createObjectURL(f); a.download = f.name; a.click(); setTimeout(() => URL.revokeObjectURL(a.href), 30000);
}
function checkObj(o) {                                               // копия могла быть изменена, поэтому каждое поле проверяется
  const s = v => typeof v === 'string' ? v.slice(0, 5000) : undefined, ll = p => Array.isArray(p) && isFinite(p[0]) && isFinite(p[1]) ? [+p[0], +p[1]] : null, col = c => /^#[0-9a-f]{6}$/i.test(c || '') ? c : undefined;
  if (!o || typeof o.id !== 'string' || typeof o.type !== 'string') return null; const r = { id: o.id.slice(0, 60), type: o.type.slice(0, 60), t: +o.t || Date.now(), ph: +o.ph || 0 }; for (const k of ['osm', 'org', 'con']) if (typeof o[k] === 'string') r[k] = o[k].slice(0, 60);
  if (Array.isArray(o.g)) { r.g = o.g.map(ll).filter(Boolean); if (r.g.length < 2) return null; } else if (!(r.p = ll(o.p))) return null;
  for (const k of ['title', 'desc', 'addr', 'cat', 'phone', 'site', 'hours', 'time', 'access', 'places', 'status', 'owner', 'email', 'floor', 'num', 'ek']) if (s(o[k])) r[k] = s(o[k]); if (/^\d{4}-\d\d-\d\d$/.test(o.date || '')) r.date = o.date; if (col(o.color)) r.color = o.color;
  for (const [k, a, b, d] of [['dir', 0, 360, 0], ['fov', 10, 360, 70], ['range', 1, 1000, 40], ['height', 0, 300, 4]]) if (o.type === 'camera') r[k] = clamp(isFinite(o[k]) ? +o[k] : d, a, b);
  if (o.type === 'camera') { const k = parseInt(o.keep, 10), D = v => /^\d{4}-\d\d-\d\d$/.test(v || '') ? v : '', H2 = v => /^\d\d:\d\d$/.test(v || '') ? v : ''; if (k > 0 && k < 3700) r.keep = k; if (Array.isArray(o.reqs)) r.reqs = o.reqs.filter(q => q && D(q.date)).map(q => ({ id: typeof q.id === 'string' && !q.id.includes('|') ? q.id.slice(0, 60) : uid(), t: +q.t || Date.now(), s: RS[q.s] ? q.s : 'new', date: q.date, a: H2(q.a), b: H2(q.b), until: D(q.until), x: s(q.x) || '', log: (Array.isArray(q.log) ? q.log : []).filter(l => l && RS[l.s]).map(l => ({ t: +l.t || Date.now(), s: l.s, w: s(l.w) || '', x: s(l.x) || '' })) })); }
  if (/^(yes|no)$/.test(o.walk || '')) r.walk = o.walk; if (Number.isFinite(o.wide)) r.wide = clamp(o.wide, 2, 30);
  if (o.type === 'meet') { for (const [k, a, b] of [['dur', 5, 1440], ['rem', -1, 10080]]) if (Number.isFinite(o[k])) r[k] = clamp(o[k], a, b); if (MST[o.st]) r.st = o.st; if (s(o.cal)) r.cal = s(o.cal); if (!/^\d\d:\d\d$/.test(r.time || '')) delete r.time; }
  if (Array.isArray(o.tags)) r.tags = o.tags.map(s).filter(Boolean); if (Array.isArray(o.al)) r.al = o.al.map(s).filter(Boolean).slice(0, 50); if (Array.isArray(o.contacts)) r.contacts = o.contacts.map(c => ({ id: typeof c.id === 'string' ? c.id.slice(0, 60) : uid(), n: s(c.n) || '', r: s(c.r) || '', p: s(c.p) || '', ...(s(c.e) ? { e: s(c.e) } : {}) })); return r;
}
async function importAll(file) {
  try {
    let d = JSON.parse(await file.text()); if (d.app === 'kentron3d' && d.v === 2) { d = await openBackup(d); if (!d) return; } if (d.app !== 'kentron3d' || !Array.isArray(d.objs)) throw 0; const os = d.objs.map(checkObj).filter(Boolean);
    if (!await ask('Загрузить копию?', `В файле объектов: ${os.length}. Они добавятся к вашим; совпадающие заменятся.`, 'Загрузить')) return;
    for (const t of d.types || []) if (t && typeof t.id === 'string' && /^c\w+$/.test(t.id) && t.name && /^#[0-9a-f]{6}$/i.test(t.color)) { const n = { id: t.id, name: String(t.name).slice(0, 80), many: String(t.name).slice(0, 80), icon: IC[t.icon] ? t.icon : 'pin', color: t.color, geom: 'point', org: !!t.org, f: ['date'] }; S.types = [...S.types.filter(x => x.id !== n.id), TF(n)]; }
    await setS('types', S.types); for (const [k, v] of Object.entries(d.floors || {})) if (+v > 0 && +v <= 60) S.floors[k] = +v; await setS('floors', S.floors); for (const [k, v] of Object.entries(d.lv || {})) if (/^[nwr][\d.]+$/.test(k) && Number.isInteger(v) && v >= -5 && v <= 60 && v) S.lv[k] = v; await setS('lv', S.lv);
    const s5 = v => typeof v === 'string' ? v.slice(0, 3000) : ''; for (const [k, v] of Object.entries(d.bld || {})) if (/^[wr][\d.]+$/.test(k) && v && Array.isArray(v.c)) S.bld[k] = { c: v.c.filter(c => c && typeof c === 'object').slice(0, 50).map(c => ({ id: s5(c.id).slice(0, 60) || uid(), r: s5(c.r), n: s5(c.n), p: s5(c.p), e: s5(c.e), x: s5(c.x) })) }; await setS('bld', S.bld);
    for (const w of Array.isArray(d.wait) ? d.wait.slice(0, 5000) : []) if (w && typeof w.n === 'string' && Array.isArray(w.c)) { const n = { id: s5(w.id).slice(0, 60) || uid(), n: s5(w.n), a: s5(w.a), c: w.c.filter(c => c && typeof c === 'object').slice(0, 500).map(c => ({ id: s5(c.id).slice(0, 60) || uid(), n: s5(c.n), r: s5(c.r), p: s5(c.p), ...(c.e ? { e: s5(c.e) } : {}) })) }; S.wait = [...S.wait.filter(x => x.id !== n.id), n]; } await setS('wait', S.wait);
    for (const p of d.photos || []) if (p && typeof p.b === 'string') await putPhoto({ id: String(p.id), obj: String(p.obj), b: unb64(p.b).buffer });
    for (const o of os) { await putObj(o); S.objs = S.objs.filter(q => q.id !== o.id); S.objs.push(o); } settle(); buildCity(); close(); refresh(); toast(`Загружено объектов: ${os.length}`);
  } catch (e) { toast('Это не файл резервной копии Кентрон 3D'); }
}

/* ───────── Контакты из телефонной книги iPhone ─────────
   Safari не даёт приложению читать «Контакты», поэтому их выгружают файлом .vcf. Файл читается на телефоне и никуда не отправляется. */
function parseVcf(txt) {
  const out = []; let c = null; const lines = txt.replace(/^\uFEFF/, '').split(/\r\n|\n|\r/), un = v => v.replace(/\\n/gi, '\n').replace(/\\([,;:\\])/g, '$1').trim();
  const parts = v => { const r = ['']; for (let i = 0; i < v.length; i++) { if (v[i] === '\\') r[r.length - 1] += v[i] + (v[++i] || ''); else if (v[i] === ';') r.push(''); else r[r.length - 1] += v[i]; } return r.map(un); };
  for (let i = 0; i < lines.length; i++) {
    const m = lines[i].match(/^(?:([\w-]+)\.)?([\w-]+)((?:;[^:"]*(?:"[^"]*")?)*):/); if (!m) continue; const K = m[2].toUpperCase(), P = m[3].toUpperCase(), use = /^(BEGIN|END|N|FN|ORG|TITLE|TEL|EMAIL|ADR|X-ABLABEL|X-ABSHOWAS)$/.test(K); let l = [lines[i].slice(m[0].length)];
    const qp = /QUOTED-PRINTABLE/.test(P); while (i + 1 < lines.length && (/^[ \t]/.test(lines[i + 1]) || (qp && /=$/.test(l[l.length - 1])))) { i++; if (use) { if (qp) l[l.length - 1] = l[l.length - 1].replace(/=$/, ''); l.push(qp ? lines[i].replace(/^[ \t]/, '') : lines[i].slice(1)); } }
    if (!use) continue; let v = l.join(''); if (qp) try { v = decodeURIComponent(v.replace(/%/g, '%25').replace(/=([0-9A-F]{2})/gi, '%$1')); } catch (e) { }
    if (K === 'BEGIN') { c = { tel: [], em: [], ad: [], lb: {} }; continue; } if (!c) continue;
    if (K === 'END') { for (const a of c.ad) { const b = c.lb[a.g] || ''; if (b) a.home = /home|дом/i.test(b) && !/work|раб/i.test(b); } out.push(c); c = null; }
    else if (K === 'N') { const p = parts(v); c.nm = [p[0], p[1], p[2]].filter(Boolean).join(' '); } else if (K === 'FN') c.fn = un(v); else if (K === 'ORG') { const p = parts(v); c.org = p[0].replace(/\s+/g, ' '); c.dep = p.slice(1).filter(Boolean).join(', '); }
    else if (K === 'TITLE') c.job = un(v); else if (K === 'TEL') { const t = un(v).replace(/^tel:/i, ''); if (t.replace(/\D/g, '').length > 2 && !/FAX/.test(P)) c.tel.push(t); } else if (K === 'EMAIL') c.em.push(un(v)); else if (K === 'X-ABLABEL') c.lb[m[1]] = v; else if (K === 'X-ABSHOWAS') c.co = /COMPANY/i.test(v);
    else if (K === 'ADR') { const p = parts(v), s = [p[2], p[1]].filter(Boolean).join(' ').replace(/\s*\n\s*/g, ', '); if (s) c.ad.push({ s, city: p[3] || '', g: m[1], home: /HOME/.test(P) }); }
  }
  return out;
}
/* Одно и то же имя по-русски, по-армянски и по-английски сводится к общей записи: Абовян, Աբովյան, Abovyan */
const HYL = { ա: 'a', բ: 'b', գ: 'g', դ: 'd', ե: 'e', զ: 'z', է: 'e', ը: 'y', թ: 't', ժ: 'zh', ի: 'i', լ: 'l', խ: 'kh', ծ: 'ts', կ: 'k', հ: 'h', ձ: 'dz', ղ: 'gh', ճ: 'ch', մ: 'm', յ: 'y', ն: 'n', շ: 'sh', ո: 'o', չ: 'ch', պ: 'p', ջ: 'j', ռ: 'r', ս: 's', վ: 'v', տ: 't', ր: 'r', ց: 'ts', ւ: 'v', փ: 'p', ք: 'k', և: 'ev', օ: 'o', ֆ: 'f' };
const RUL = { а: 'a', б: 'b', в: 'v', г: 'g', д: 'd', е: 'e', ё: 'e', ж: 'zh', з: 'z', и: 'i', й: 'y', к: 'k', л: 'l', м: 'm', н: 'n', о: 'o', п: 'p', р: 'r', с: 's', т: 't', у: 'u', ф: 'f', х: 'kh', ц: 'ts', ч: 'ch', ш: 'sh', щ: 'sh', ъ: '', ы: 'i', ь: '', э: 'e', ю: 'yu', я: 'ya' };
const sk = s => [...String(s || '').toLowerCase().replace(/ու/g, 'u')].map(c => HYL[c] ?? RUL[c] ?? c).join('').replace(/dzh/g, 'j').replace(/zh/g, 'j').replace(/kh|x/g, 'h').replace(/gh/g, 'g').replace(/dz/g, 'z').replace(/ts|tz|ch/g, 'c').replace(/sh/g, 's').replace(/ck|q/g, 'k').replace(/w/g, 'v').replace(/y/g, 'i').replace(/[^\p{L}\p{N}]/gu, '').replace(/(\D)\1+/gu, '$1');
const skw = s => String(s || '').toLowerCase().split(/[^\p{L}\p{N}]+/u).filter(Boolean), skSet = s => new Set(s.split(' ').map(sk));
const STOPW = skSet('ул улица улицы ulica ulitsa str street st пр просп проспект prospect ave avenue pr pog poghota փ փող փողոց փողոցի պ պող պողոտա пер переулок lane նրբանցք пл площадь square հրապարակ д дом house bld building շ շենք տուն tun г город city ք քաղաք yerevan erevan ереван երևան երեւան armenia армения հայաստան рядом возле'), FLATW = skSet('кв квартира apt apartment ap flat բն բնակարան бн офис оф office off գրասենյակ этаж эт floor fl հարկ hark подъезд под մուտք комн каб room'), LEGAL = skSet('ооо оао зао ао пао ип llc ltd cjsc ojsc jsc inc co company компания սպը ՍՊԸ փբը ՓԲԸ բբը ԲԲԸ աձ ԱՁ ԱԿ');
const nameW = s => { const l = skw(s).map(sk).filter(Boolean), r = l.filter(w => !LEGAL.has(w)); return r.length ? r : l; }, nameK = s => nameW(s).join('');
const houseN = v => { const m = String(v).match(/^\D{0,2}(\d+(?:\/\d+)*)[-\s]*(\p{L}?)$/u); return m ? m[1] + ({ a: 'a', b: 'b' }[sk(m[2])] || sk(m[2])) : ''; };
let AIX = null, AIM = null;
function addrIndex() {                                               // улица → слова её названия на всех языках и дома
  if (AIX && AIM === S.map) return AIX; const by = new Map(), q = new Map(S.map.streets.map(s => [s.n, s.q]));
  for (const b of S.map.b) { if (b.of || !b.a) continue; const i = b.a.lastIndexOf(', '), s = i > 0 ? b.a.slice(0, i) : '', h = i > 0 ? houseN(b.a.slice(i + 2)) : ''; if (!h) continue; let e = by.get(s); if (!e) { const f = t => [...new Set(skw(t).map(sk).filter(w => w.length > 1 && !STOPW.has(w)))]; by.set(s, e = { n: s, own: f(s).length, w: f(s + ' ' + (q.get(s) || '')), h: new Map() }); } if (!e.h.has(h)) e.h.set(h, b); }
  AIM = S.map; return AIX = [...by.values()];
}
const near2 = (a, b) => a === b || (Math.min(a.length, b.length) > 3 && Math.abs(a.length - b.length) < 4 && (() => { const k = Math.max(4, Math.min(a.length, b.length) - 1); return a.slice(0, k) === b.slice(0, k); })());
function findAddr(s) {                                               // { b, rough } — дом найден; { l } — подходит несколько
  const t = String(s || '').replace(/(\d)\s*[\/\\]\s*(\d)/g, '$1/$2').split(/[\s,;.()"«»№#]+/).filter(Boolean), ws = []; let h = '', skip = false;
  for (let i = 0; i < t.length; i++) { const x = t[i], k = sk(x); if (/^\d/.test(x)) { if (skip) { skip = false; continue; } if (/^(00|37)\d\d$/.test(x)) continue; const nx = t[i + 1]; if (nx && FLATW.has(sk(nx)) && h) { i++; continue; } if (!h) { h = houseN(x); if (h && /\d$/.test(h) && nx && /^\p{L}$/u.test(nx)) { h = houseN(x + nx); i++; } } continue; } skip = FLATW.has(k) && !!k; if (skip || STOPW.has(k) || k.length < 2) continue; for (const w of x.split('-')) { const z = sk(w); if (z.length > 1) ws.push(z); } }
  if (!h || !ws.length) return null; const base = h.match(/^\d+/)[0]; let st = addrIndex().filter(e => ws.every(w => e.w.some(v => near2(w, v)))); if (!st.length) return null; const full = st.filter(e => e.own === ws.length); if (full.length) st = full;
  let l = st.map(e => e.h.get(h)).filter(Boolean); if (l.length === 1) return { b: l[0] }; if (l.length) return { l }; if (h === base) return null; l = st.map(e => e.h.get(base)).filter(Boolean); return l.length === 1 ? { b: l[0], rough: 1 } : l.length ? { l } : null;
}
function namesake(org) {                                             // места карты с таким же и с похожим названием
  const w = nameW(org), key = w.join(''), same = [], like = []; if (key.length < 2) return { same, like }; const gen = new Set(Object.values(KIND).map(nameK)).has(key);
  for (const p of S.map.p) { if (p.s > 0 || !p.id) continue; if (!p.kw) p.kw = ' ' + nameW(p.q).join(' ') + ' '; if (!p.kw.includes(' ' + w.join(' ') + ' ')) { if (!(key.length > 4 && nameK(p.n) === key)) continue; same.push(p); continue; } (!gen && w.length >= nameW(p.n).length ? same : like).push(p); }
  return { same, like };
}
const digits = p => String(p || '').replace(/\D/g, '').slice(-8), sameMan = (a, b) => { const x = splitTel(a.p).map(digits), y = splitTel(b.p).map(digits); return x.length && y.length ? x.some(v => y.includes(v)) : sk(a.n) === sk(b.n); };
const mergeMen = (to, from) => { let n = 0; for (const c of from) if (!to.some(x => sameMan(x, c))) { to.push(c); n++; } return n; };
function planVcf(cards, home) {
  const by = new Map(), st = { all: cards.length, no: 0, home: 0 };
  for (const c of cards) {
    if (!c.org) { st.no++; continue; } const k = nameK(c.org) || c.org.toLowerCase(), n = c.nm || (c.fn && nameK(c.fn) !== k ? c.fn : ''), tel = [...new Map(c.tel.map(t => [digits(t), t])).values()].join('; '); if (!n && !tel && !c.em.length) { st.no++; continue; }
    let g = by.get(k); if (!g) by.set(k, g = { n: c.org, l: [] }); const hm = c.ad.filter(a => a.home); if (hm.length) st.home++; const ad = c.ad.filter(a => home || !a.home);
    g.l.push({ c: { id: uid(), n: n || '', r: [c.job, c.dep].filter(Boolean).join(', ') || (n ? '' : 'Общий номер'), p: tel, ...(c.em.length ? { e: c.em.join('; ') } : {}) }, ad });
  }
  const rows = [];
  for (const g of by.values()) {
    const key = nameK(g.n), mine = S.objs.filter(o => o.type !== 'meet' && named(o, key)), wt = S.wait.find(w => nameK(w.n) === key), ns = namesake(g.n), at = new Map(), rest = [];
    const put = (id, t, c) => { let e = at.get(id); if (!e) at.set(id, e = { n: g.n, ...t, l: [] }); e.l.push(c); };
    for (const m of g.l) {
      const kn = mine.find(o => (o.contacts || []).some(c => sameMan(c, m.c))); if (kn) { put('o' + kn.id, { o: kn }, m.c); continue; }
      let done = false; for (const a of m.ad) { if (a.city && !/erevan/.test(sk(a.city))) continue; const f = findAddr(a.s); if (!f || !f.b) continue; const b = f.b, dist = q => Math.hypot(q[0] - b.c[0], q[1] - b.c[1]), o = mine.find(o => o.b === b || dist(o.xy) < 40), p = !o && ns.same.filter(p => p.b === b || dist([p.x, p.y]) < 40)[0]; if (o) put('o' + o.id, { o }, m.c); else if (p) p.own ? put('o' + p.own.id, { o: p.own }, m.c) : put('p' + p.id, { p }, m.c); else put('b' + b.id, { b, rough: f.rough, addr: a.s }, m.c); done = true; break; }
      if (!done) rest.push(m);
    }
    if (rest.length) { const pub = e => e && (!e.o || isO(e.o)) ? e : null, only = pub(at.size === 1 ? [...at.values()][0] : at.size ? null : mine.length === 1 ? { o: mine[0] } : !mine.length && ns.same.length === 1 ? (ns.same[0].own ? { o: ns.same[0].own } : { p: ns.same[0] }) : null), far = rest.filter(m => m.ad.length && !(only && only.l)), free = only ? rest.filter(m => !far.includes(m) && !(wt && wt.c.some(c => sameMan(c, m.c)))) : []; if (free.length) { const id = only.o ? 'o' + only.o.id : only.p ? 'p' + only.p.id : 'b' + only.b.id; for (const m of free) put(id, only, m.c); } const w = rest.filter(m => !free.includes(m)); if (w.length) { const as = [...new Set(w.flatMap(m => m.ad.map(a => a.s + (a.city && !/erevan/.test(sk(a.city)) ? ', ' + a.city : ''))))]; const f = as[0] && findAddr(as[0]), out = as[0] && !w.some(m => m.ad.some(a => !a.city || /erevan/.test(sk(a.city)))); at.set('w', { n: g.n, w: 1, addr: as[0] || '', why: out ? 'Адрес не в Ереване' : f && f.l ? 'Подходит несколько домов, выберите потом' : as[0] ? 'Адрес не найден на карте' : ns.same.length + mine.length > 1 ? 'На карте таких несколько, выберите потом' : 'Адрес не указан', l: w.map(m => m.c) }); } }
    rows.push(...at.values());
  }
  return { rows: rows.sort((a, b) => (a.w || 0) - (b.w || 0) || a.n.localeCompare(b.n, 'ru')), st };
}
const men = n => n + ' ' + plural(n, 'контакт', 'контакта', 'контактов');
async function importVcf(file) {
  let cards; try { cards = parseVcf(await file.text()); } catch (e) { cards = []; } if (!cards.length) return toast('В этом файле нет контактов. Нужен файл .vcf из «Контактов»'); if (!cards.some(c => c.org)) return toast('В этом файле ни у одного контакта не указана компания');
  let home = false, plan, off = new Set(); const key = r => (r.w ? 'w' : r.o ? 'o' + r.o.id : r.p ? 'p' + r.p.id : 'b' + r.b.id) + '|' + r.n;
  const sub = r => r.w ? r.why + (r.addr ? ': ' + r.addr : '') : r.o ? 'К вашей организации' + (r.o.addr ? ': ' + r.o.addr : '') : r.p ? 'Есть на карте' + (r.p.a || r.p.b && r.p.b.a ? ': ' + (r.p.a || r.p.b.a) : '') : 'По адресу: ' + r.b.a + (r.rough ? ' (номер дома примерный)' : '');
  const draw = () => {
    plan = planVcf(cards, home); const { rows, st } = plan, on = rows.filter(r => !off.has(key(r))), n = on.reduce((s, r) => s + r.l.length, 0), y = body.scrollTop;
    const sec = (t, l) => l.length ? `<h3>${t}: ${l.length}</h3>` + l.map(r => { const i = rows.indexOf(r); return `<button class="tg${off.has(key(r)) ? '' : ' on'}" data-a="t" data-v="${i}" role="switch" aria-checked="${!off.has(key(r))}" style="padding:8px 0"><span style="min-width:0;overflow-wrap:anywhere"><b>${esc(r.n)}</b><br><span class="m s">${esc(men(r.l.length) + ' · ' + sub(r))}</span></span><i></i></button>`; }).join('') : '';
    open('Перенести контакты', `<p class="m">В файле контактов: ${st.all}. С компанией: ${st.all - st.no}. Остальные не переносятся.</p>${st.home ? `<button class="tg${home ? ' on' : ''}" data-a="home" role="switch" aria-checked="${home}"><span>Брать адреса с пометкой «домашний»<br><span class="m s">Таких контактов: ${st.home}. Включите, если под ней записан адрес компании.</span></span><i></i></button>` : ''}<button class="btn" data-a="all" style="margin:12px 0 0">${off.size ? 'Выбрать все' : 'Снять все'}</button>${sec('Встанут на карту', rows.filter(r => !r.w))}${sec('Без места на карте', rows.filter(r => r.w))}`, `<button class="btn" data-a="close">Отмена</button><button class="btn p w" data-a="ok"${n ? '' : ' disabled'}>Перенести: ${n}</button>`, {
      home: () => { home = !home; off = new Set(); draw(); }, t: v => { const k = key(rows[+v]); off.has(k) ? off.delete(k) : off.add(k); draw(); }, all: () => { off = off.size ? new Set() : new Set(rows.map(key)); draw(); },
      ok: async (v, b) => { b.disabled = true; try { await takeVcf(on); } catch (e) { b.disabled = false; toast('Не удалось сохранить: проверьте свободное место'); } }
    }, 'tall'); body.scrollTop = y;
  };
  draw();
}
const spotIn = (b, k) => { const n = S.objs.filter(o => isO(o) && o.b === b).length + k, a = n * 2.4, r = n ? 3 : 0; return [b.c[0] + r * Math.cos(a), b.c[1] + r * Math.sin(a)]; };
const makeOrg = (n, b, xy) => ({ id: uid(), type: 'org', t: Date.now(), p: toLL(...xy), addr: b && b.a || nearAddr(...xy) || '', title: n });
async function takeVcf(rows) {
  let n = 0, dup = 0; const W = S.wait.map(w => ({ ...w, c: [...w.c] }));
  for (const r of rows) {
    if (r.w) { const k = nameK(r.n); let w = W.find(w => nameK(w.n) === k); const known = S.objs.filter(o => named(o, k)).flatMap(o => o.contacts || []), l = r.l.filter(c => !known.some(x => sameMan(x, c))); dup += r.l.length - l.length; if (!l.length) continue; if (!w) W.push(w = { id: uid(), n: r.n, a: '', c: [] }); if (r.addr && !w.a) w.a = r.addr; const a = mergeMen(w.c, l); n += a; dup += l.length - a; continue; }
    const o = r.o || (r.p ? r.p.own || fromPoi(r.p) : makeOrg(r.n, r.b, spotIn(r.b, 0))), l = [...(o.contacts || [])], a = mergeMen(l, r.l); dup += r.l.length - a; n += a; const wi = W.findIndex(w => nameK(w.n) === nameK(r.n)); if (wi >= 0) { W[wi].c = W[wi].c.filter(c => !l.some(x => sameMan(x, c))); if (!W[wi].c.length) W.splice(wi, 1); } if (!a) continue;
    const s = { ...o, contacts: l }; await putObj(s); o.contacts = l; if (!S.objs.includes(o)) S.objs.push(o); place(o); linkOsm();
  }
  S.wait = W; await setS('wait', W); settle(); buildCity(); navDirty(); refresh(); const t = `Перенесено: ${n}` + (dup ? `. Уже были: ${dup}` : ''); if (W.length) showWait(); else { S.contact = false; showList(); } toast(t);
}
function showWait(to) {                                                // компании, для которых место ещё не выбрано
  const l = [...S.wait].sort((a, b) => a.n.localeCompare(b.n, 'ru')), R = q => { const w = words(q); $('#wr').innerHTML = l.filter(e => { const h = waitHay(e); return w.every(x => h.includes(x)); }).map(e => `<button class="li" data-a="w" data-v="${esc(e.id)}">${dotIcon(BASE[0])}<span><b>${esc(e.n)}</b><span class="m s">${esc([men(e.c.length), e.a].filter(Boolean).join(' · '))}</span></span></button>`).join('') || '<p class="m">Ничего не нашлось.</p>'; };
  UI.list = false; UI.sel = null; highlight(null); if (!l.length) return showList();
  if (!to || !(to.o || to.p)) to = null; open(to ? 'Добавить из контактов' : 'Без места на карте', `<p class="m">${to ? `Выберите компанию для «${esc(to.o ? to.o.title || typeOf(to.o).name : to.p.n)}».` : `Этих компаний: ${l.length}. Звонить можно уже сейчас. Откройте компанию, чтобы добавить её к точке на карте.`}</p><input id="wq" type="search" autocomplete="off" placeholder="Компания, имя, телефон" aria-label="Поиск"><div id="wr"></div>`, to ? '<button class="btn w" data-a="back">Назад</button>' : '', { w: v => waitCard(v, to), back: () => to.o ? showObj(to.o) : showPoi(to.p) }, 'tall'); R(''); UI.onInput = e => { if (e.target.id === 'wq' && e.type === 'input') R(e.target.value); };
}
const waitHay = e => [e.n, e.a, ...e.c.flatMap(c => [c.n, c.r, c.p, c.e])].filter(Boolean).join(' ').toLowerCase();
function joinTo(o, l, name, addr) {                                  // добавить людей, название и адрес к точке, ничего в ней не затирая
  const c = [...(o.contacts || [])]; mergeMen(c, l); const n = { contacts: c }, k = nameK(name); if (name && !named(o, k)) n.al = [...(o.al || []), name];
  if (addr) { const f = findAddr(addr), b = f && f.b; if (!o.addr) n.addr = b ? b.a : addr; else if (!(b && (b === o.b || b.a === o.addr)) && sk(addr) !== sk(o.addr) && !String(o.desc || '').includes(addr)) n.desc = [o.desc, 'Адрес из контактов: ' + addr].filter(Boolean).join('\n'); }
  return n;
}
async function putInto(o, n) { try { await putObj({ ...o, ...n }); } catch (x) { toast('Не удалось сохранить: проверьте свободное место'); return false; } Object.assign(o, n); return commit(place(o)); }
const NOJOIN = /^(meet|fence|pass)$/;
function waitCard(id, to) {                                          // to — точка, из которой открыли список: { o } или { p }
  const e = S.wait.find(x => x.id === id); if (!e) return showWait(); UI.list = false; const { same, like } = namesake(e.n), sug = [...same, ...like].slice(0, 12), off = new Set(); let found = [];
  const save = async (o, fresh) => {
    const l = e.c.filter(c => !off.has(c.id)); if (!l.length) return toast('Выберите хотя бы одного человека'); if (!await putInto(o, fresh ? { contacts: l } : joinTo(o, l, e.n, e.a))) return;
    const rest = e.c.filter(c => off.has(c.id)), W = rest.length ? S.wait.map(x => x === e ? { ...e, c: rest } : x) : S.wait.filter(x => x !== e); await setS('wait', W); S.wait = W; toast(fresh ? 'Поставлено на карту' : 'Добавлено к точке'); showObj(o, true);
  };
  const add = t => save(t.o || t.p.own || fromPoi(t.p)), row = (a, v, t, s) => `<button class="li" data-a="${a}" data-v="${v}"><span><b>${esc(t)}</b><span class="m s">${esc(s || '')}</span></span></button>`, tn = to && (to.o ? to.o.title || typeOf(to.o).name : to.p.n);
  open(e.n, (e.a ? `<p class="m">Адрес в контактах: ${esc(e.a)}</p>` : '') + e.c.map(callRow).join('') + (e.c.length > 1 ? `<h3>Кого добавить</h3><div class="chips">${e.c.map((c, i) => `<button class="chip on" data-a="who" data-v="${i}" aria-pressed="true">${esc(c.n || c.r || c.p)}</button>`).join('')}</div>` : '')
    + (to ? `<button class="btn p" style="width:100%;margin-top:16px" data-a="to">Добавить к «${esc(tn)}»</button>` : `<h3>К существующей точке</h3><button class="btn p" data-a="pick">${ic('search', 20)}Выбрать организацию или точку</button>${sug.length ? '<p class="m s" style="margin:12px 0 0">Похожие на карте:</p>' + sug.map(p => row('p', esc(p.id), p.own ? p.own.title : p.n, [p.o ? '' : p.k, p.a || p.b && p.b.a].filter(Boolean).join(' · '))).join('') : ''}<h3>Или новой точкой</h3><button class="btn" data-a="map">${ic('pin', 20)}Указать место на карте</button><label class="f" style="margin-top:14px"><span>Найти дом по адресу</span><input id="wa" autocomplete="off" placeholder="Абовяна 12"></label><div id="wl"></div><button class="btn d" data-a="del" style="margin-top:18px">${ic('trash', 20)}Удалить компанию и её контакты</button>`), `<button class="btn w" data-a="back">К списку</button>`, {
    back: () => showWait(to), who: (v, b) => { const c = e.c[+v].id; off.has(c) ? off.delete(c) : off.add(c); b.classList.toggle('on', !off.has(c)); b.setAttribute('aria-pressed', !off.has(c)); }, to: () => add(to), p: v => add({ p: S.poi.get(v) }), pick: () => pickTarget('Куда добавить: ' + e.n, add, () => waitCard(id)),
    b: v => { const b = found[+v]; save(makeOrg(e.n, b, spotIn(b, 0)), true); }, map: () => { if (off.size === e.c.length) return toast('Выберите хотя бы одного человека'); close(); startDraw({ geom: 'point', name: e.n, color: BASE[0].color }, null, h => { const o = makeOrg(e.n, h.b, [h.x, h.y]); if (h.b && h.z > .3 && h.z < heightOf(h.b) - .3) o.floor = String(clamp(Math.floor(h.z / floorH(h.b)) + 1, 1, floorsOf(h.b))); save(o, true); }); },
    del: async () => { if (!await ask('Удалить из приложения?', `${e.n}: ${men(e.c.length)}. В «Контактах» iPhone ничего не изменится.`, 'Удалить')) return; const W = S.wait.filter(x => x !== e); await setS('wait', W); S.wait = W; showWait(); }
  }, 'tall');
  if (to) return; const look = q => { const f = findAddr(q); found = !f ? [] : f.b ? [f.b] : f.l; $('#wl').innerHTML = found.map((b, i) => row('b', i, b.a, 'Поставить сюда')).join('') || (q.trim().length > 3 ? '<p class="m s">Такого дома на карте не нашлось. Нужны улица и номер дома.</p>' : ''); };
  UI.onInput = x => { if (x.target.id === 'wa' && x.type === 'input') look(x.target.value); }; if (e.a) { $('#wa').value = e.a; look(e.a); }
}
/* Выбор существующей точки: поиском или нажатием на карте. done получает { o } — мой объект или { p } — место с карты */
function pickTarget(title, done, back, only, skip) {
  let l = []; UI.list = false; UI.sel = null; highlight(null); const ok = o => o !== skip && !NOJOIN.test(o.type), P = p => p.id && !(p.s > 0);
  const draw = q => {
    const w = words(q), f = h => w.every(x => h.includes(x)), rank = t => { const n = t.toLowerCase(), z = q.trim().toLowerCase(); return n === z ? 0 : n.startsWith(z) ? 1 : 2; }, d = (x, y) => Math.hypot(x - C.x, y - C.y);
    const all = only || (w.length ? [...S.objs.filter(o => ok(o) && f(hay(o))).map(o => ({ o })), ...S.map.p.filter(p => P(p) && !p.own && f(p.q + ' ' + (p.a || '').toLowerCase())).map(p => ({ p }))] : S.objs.filter(ok).map(o => ({ o })));
    l = all.map(e => ({ ...e, n: e.o ? e.o.title || typeOf(e.o).name : e.p.n, d: e.o ? d(...e.o.xy) : d(e.p.x, e.p.y) })).sort((a, b) => (w.length ? rank(a.n) - rank(b.n) : 0) || a.d - b.d).slice(0, 60);
    $('#pr').innerHTML = (only || w.length || !l.length ? '' : '<h3>Мои точки рядом</h3>') + (l.map((e, i) => `<button class="li" data-a="e" data-v="${i}">${e.o ? dotIcon({ color: colorOf(e.o), icon: typeOf(e.o).icon }, hasMen(e.o)) : `<span class="ico" style="background:var(--card);color:var(--ink)">${ic('pin', 22)}</span>`}<span><b>${esc(e.n)}</b><span class="m s">${esc((e.o ? [typeOf(e.o).name, e.o.addr] : [e.p.o ? '' : e.p.k, e.p.a || e.p.b && e.p.b.a]).filter(Boolean).join(' · '))}</span></span></button>`).join('') || (w.length ? '<p class="m">Ничего не нашлось. Попробуйте показать место на карте.</p>' : ''));
  };
  open(title, (only ? '' : `<input id="pq" type="search" autocomplete="off" placeholder="Название, адрес, телефон" aria-label="Поиск точки"><button class="btn" style="margin-top:12px" data-a="map">${ic('pin', 20)}Показать на карте</button>`) + '<div id="pr"></div>', `<button class="btn w" data-a="back">Назад</button>`, {
    back, e: v => done(l[+v]), map: () => {
      close(); S.cat = ''; refresh(); UI.pick = { ok, hit: e => { off(); done(e); }, house: b => { const o = [...S.objs.filter(o => ok(o) && (o.b === b || (!o.b && inPoly(b.r, ...o.xy)))).map(o => ({ o })), ...(S.inB.get(b) || []).filter(p => P(p) && !p.own).map(p => ({ p }))]; if (!o.length) return toast('В этом здании точек пока нет'); off(); pickTarget(b.n || b.a || 'Здание', done, () => pickTarget(title, done, back, null, skip), o, skip); } };
      const off = () => { UI.pick = null; $('#place').hidden = true; bars(); act = {}; }; bars(); $('#place').hidden = false; $('#place').innerHTML = '<p>Нажмите на иконку точки или на здание, где она находится.</p><div class="row"><button class="btn w" data-a="pc">Отмена</button></div>'; act = { pc: () => { off(); pickTarget(title, done, back, null, skip); } };
    }
  }, 'tall'); draw(''); UI.onInput = x => { if (x.target.id === 'pq' && x.type === 'input') draw(x.target.value); };
}
function moveMen(o) {                                                // контакты этой точки — в другую, например если приложение поставило её рядом с уже существующей
  pickTarget('Куда перенести контакты', async t => {
    const to = t.o || t.p.own || fromPoi(t.p); if (to === o) return toast('Это та же самая точка'); const nm_ = to.title || typeOf(to).name; if (!await putInto(to, joinTo(to, o.contacts || [], o.title, o.addr))) return; for (const a of o.al || []) if (!named(to, nameK(a))) to.al = [...(to.al || []), a]; await putObj(to);
    const cs = [...camsOf(o), ...meetsOf(o)], keep = o.ph > 0 || !isO(to) && cs.length; if (!keep && await ask('Удалить прежнюю точку?', `Контакты теперь в «${nm_}». «${o.title || 'Прежняя точка'}» больше не нужна?${cs.length ? ' Её камеры и встречи перейдут к новой.' : ''}`, 'Удалить', 'Оставить')) { for (const c of cs) { c.org = to.id; await putObj(c); place(c); } await DB.run('objs', 'readwrite', s => s.delete(o.id)); S.objs = S.objs.filter(q => q !== o); linkOsm(); navDirty(); if (o.b) reseat(o.b); }
    else { delete o.contacts; await commit(o); } refresh(); toast('Контакты перенесены'); showObj(to, true);
  }, () => showObj(o), null, o);
}
/* PIN-код, запасной код, Face ID */
const wrapPin = async (L, raw, pin) => { L.ps = rnd(16); L.it = 600000; L.pin = await seal(await passKey(pin, L.ps, L.it), raw, 'pin'); L.fails = 0; L.until = 0; };
const ALPH = '23456789ABCDEFGHJKMNPQRSTVWXYZ', normCode = c => String(c).toUpperCase().replace(/[^0-9A-Z]/g, '').replace(/[IL1]/g, 'J').replace(/[O0]/g, 'Q');
const wrapCode = async (L, raw) => { let c = ''; while (c.length < 20) { const v = rnd(1)[0]; if (v < 240) c += ALPH[v % 30]; } L.rs = rnd(16); L.rit = 100000; L.rec = await seal(await passKey(c, L.rs, L.rit), raw, 'code'); return c.match(/.{4}/g).join('-'); };
const lockEl = $('#lock'); let locked = false, padKey = null;
const lockHide = () => { lockEl.hidden = true; lockEl.innerHTML = ''; padKey = null; };
document.addEventListener('keydown', e => { if (padKey && !lockEl.hidden && (/^\d$/.test(e.key) || e.key === 'Backspace')) padKey(e.key); });
function pad({ title, sub = '', bad, cancel, bio, forgot, until = 0 }) {   // цифровая панель; отдаёт { pin } или { go: 'cancel' | 'bio' | 'forgot' }
  return new Promise(r => {
    let v = '', tm = 0; lockEl.hidden = false; const wait = () => until > Date.now(), end = x => { clearInterval(tm); padKey = null; r(x); };
    lockEl.innerHTML = `<div class="pad"><div class="lk">${ic('lock', 34)}</div><h1>${esc(title)}</h1><p id="ps" class="${bad ? 'bad' : 'm'}" role="status">${esc(sub)}</p><div class="dots" aria-hidden="true">${'<i></i>'.repeat(6)}</div><div class="keys">${[1, 2, 3, 4, 5, 6, 7, 8, 9].map(n => `<button data-k="${n}">${n}</button>`).join('')}${bio ? `<button data-k="bio" class="t" aria-label="Войти по Face ID">${ic('face', 32)}</button>` : '<span></span>'}<button data-k="0">0</button><button data-k="Backspace" class="t" aria-label="Стереть цифру">${ic('del', 28)}</button></div>${cancel ? '<button class="lnk2" data-k="cancel">Отмена</button>' : ''}${forgot ? '<button class="lnk2" data-k="forgot">Забыли PIN-код?</button>' : ''}</div>`;
    const dots = () => lockEl.querySelectorAll('.dots i').forEach((d, i) => d.className = i < v.length ? 'on' : ''), tickW = () => { const p = $('#ps'); if (!p) return clearInterval(tm); if (wait()) { const n = Math.ceil((until - Date.now()) / 1000); p.className = 'bad'; p.textContent = 'Слишком много попыток. Подождите ' + (n > 90 ? Math.ceil(n / 60) + ' мин' : n + ' с'); } else { clearInterval(tm); p.className = 'm'; p.textContent = 'Можно попробовать ещё раз'; } }; if (wait()) { tickW(); tm = setInterval(tickW, 500); }
    padKey = k => { if (k === 'bio' || k === 'cancel' || k === 'forgot') return end({ go: k }); if (wait() || v.length > 5) return; v = k === 'Backspace' ? v.slice(0, -1) : v + k; dots(); if (v.length === 6) setTimeout(() => end({ pin: v }), 90); };
    lockEl.onclick = e => { const b = e.target.closest('[data-k]'); if (b && padKey) padKey(b.dataset.k); };
  });
}
async function tryPin(pin) {                                         // ключ или null; после 5 ошибок паузы растут
  try { const raw = await unseal(await passKey(pin, LOCK.ps, LOCK.it), LOCK.pin, 'pin'); if (LOCK.fails) { LOCK.fails = 0; LOCK.until = 0; await DB.set('lock', LOCK); } return raw; }
  catch (e) { LOCK.fails = (LOCK.fails || 0) + 1; if (LOCK.fails >= 5) LOCK.until = Date.now() + [30, 60, 300, 900, 3600][Math.min(LOCK.fails - 5, 4)] * 1000; await DB.set('lock', LOCK); return null; }
}
async function askPin(title) { for (let bad = false; ; bad = true) { const a = await pad({ title, sub: bad ? 'PIN-код не подошёл' : '', bad, cancel: true, until: LOCK.until }); if (a.go) return null; const raw = await tryPin(a.pin); if (raw) return raw; } }
async function newPin(must) {
  for (let msg = ''; ; ) {
    const a = await pad({ title: 'Придумайте PIN-код', sub: msg || '6 цифр', bad: !!msg, cancel: !must }); if (a.go) return null; if (/^(\d)\1+$/.test(a.pin) || '01234567890'.includes(a.pin) || '09876543210'.includes(a.pin)) { msg = 'Слишком простой код, его легко угадать'; continue; }
    const b = await pad({ title: 'Повторите PIN-код', cancel: !must }); if (b.go) return null; if (a.pin === b.pin) return a.pin; msg = 'Коды не совпали, начните заново';
  }
}
function showCode(code, cancel) {                                    // запасной код: показать и убедиться, что он записан
  return new Promise(r => {
    lockEl.hidden = false; const paint = err => { lockEl.innerHTML = `<div class="pad txt2"><h1>Запасной код</h1><p>Если забудете PIN-код, данные откроет только этот код. Он же нужен, чтобы открыть резервную копию на другом телефоне. Восстановить его нельзя.</p><p class="code">${code.replace(/-/g, '-<wbr>')}</p><button class="btn" data-k="copy">Скопировать</button><p class="m s">Сохраните код отдельно от телефона: на бумаге или в менеджере паролей.</p><label class="f"><span>Введите последние 4 знака, чтобы подтвердить</span><input id="rc" autocomplete="off" autocapitalize="characters" spellcheck="false" maxlength="4"></label><p class="bad s" role="status">${err || ''}</p><button class="btn p" data-k="ok">Код сохранён</button>${cancel ? '<button class="lnk2" data-k="no">Отмена</button>' : ''}</div>`; }; paint();
    lockEl.onclick = async e => { const b = e.target.closest('[data-k]'); if (!b) return; if (b.dataset.k === 'copy') { try { await navigator.clipboard.writeText(code); b.textContent = 'Скопировано'; } catch (x) { b.textContent = 'Не удалось, перепишите вручную'; } } else if (b.dataset.k === 'no') r(false); else if ($('#rc').value.trim().toUpperCase() === code.slice(-4)) r(true); else paint('Знаки не совпали с кодом выше.'); };
  });
}
const busy = t => { lockEl.hidden = false; lockEl.innerHTML = `<div class="pad"><div class="lk">${ic('lock', 34)}</div><h1>${t}</h1></div>`; };
async function recrypt() {                                           // переписать всё в текущем режиме: с ключом или без
  for (const r of await DB.run('objs', 'readonly', s => s.getAll())) await putObj(await readObj(r));
  for (const id of await DB.run('photos', 'readonly', s => s.getAllKeys())) await putPhoto(await readPhoto(await DB.run('photos', 'readonly', s => s.get(id))));
  for (const k of ['types', 'floors', 'lv', 'bld', 'wait']) { const v = await getS(k); if (v !== undefined) await setS(k, v); }
}
const finishOff = async () => { await recrypt(); await DB.run('kv', 'readwrite', s => s.delete('lock')); LOCK = null; MK = null; };
async function setupPin() {
  const pin = await newPin(); if (!pin) return lockHide(); const raw = rnd(32), L = { v: 1, auto: 60, dirty: 1 }; busy('Готовлю ключ…'); await tick(); const code = await wrapCode(L, raw); await wrapPin(L, raw, pin); if (!await showCode(code, true)) return lockHide();
  busy('Шифрую данные…'); await tick();
  try { await DB.set('lock', L); LOCK = L; MK = await mainKey(raw); await recrypt(); delete LOCK.dirty; await DB.set('lock', LOCK); toast('Данные зашифрованы'); } catch (e) { toast('Шифрование не закончилось. Оно продолжится при следующем входе.'); }
  lockHide(); if (await bioCan() && await ask('Входить по Face ID?', 'PIN-код останется запасным способом входа.', 'Подключить', 'Не сейчас')) await bioSetup(raw);
}
const bioCan = async () => { try { return !!window.PublicKeyCredential && await PublicKeyCredential.isUserVerifyingPlatformAuthenticatorAvailable(); } catch (e) { return false; } };
async function bioGet(id, salt) { const c = await navigator.credentials.get({ publicKey: { challenge: rnd(32), allowCredentials: [{ type: 'public-key', id, transports: ['internal'] }], userVerification: 'required', timeout: 60000, extensions: { prf: { eval: { first: salt } } } } }), p = c.getClientExtensionResults().prf; return p && p.results && p.results.first; }
async function bioSetup(raw) {
  if (!await bioCan()) return toast('Face ID здесь недоступен'); if (!raw) { raw = await askPin('Введите PIN-код'); lockHide(); if (!raw) return; }
  try {
    const salt = rnd(32), c = await navigator.credentials.create({ publicKey: { challenge: rnd(32), rp: { name: 'Кентрон 3D' }, user: { id: rnd(16), name: 'Кентрон 3D', displayName: 'Кентрон 3D' }, pubKeyCredParams: [{ type: 'public-key', alg: -7 }, { type: 'public-key', alg: -257 }], authenticatorSelection: { authenticatorAttachment: 'platform', residentKey: 'preferred', userVerification: 'required' }, timeout: 60000, extensions: { prf: { eval: { first: salt } } } } });
    const p = c.getClientExtensionResults().prf; if (!p || p.enabled === false) return toast('Для входа по Face ID нужна iOS 18 или новее');
    if (!await ask('Проверка Face ID', 'Осталось один раз войти по Face ID, чтобы связать его с вашими данными.', 'Проверить')) return; const k = await bioGet(c.rawId, salt); if (!k) return toast('Для входа по Face ID нужна iOS 18 или новее');
    LOCK.bio = { id: c.rawId, salt, ...await seal(await bioKey(k), raw, 'bio') }; await DB.set('lock', LOCK); toast('Face ID подключён');
  } catch (e) { toast('Face ID не подключён. Можно повторить в настройках.'); }
}
async function bioOpen() { try { const k = await bioGet(LOCK.bio.id, LOCK.bio.salt); return k ? await unseal(await bioKey(k), LOCK.bio, 'bio') : null; } catch (e) { return null; } }
function forgot() {                                                  // вход по запасному коду или полное стирание
  return new Promise(r => {
    const paint = err => { lockEl.innerHTML = `<div class="pad txt2"><h1>Забыли PIN-код?</h1><p>Введите запасной код, который был показан при включении PIN-кода. После входа зададите новый PIN-код.</p><label class="f"><span>Запасной код</span><input id="rc" autocomplete="off" autocapitalize="characters" spellcheck="false" placeholder="XXXX-XXXX-XXXX-XXXX-XXXX"></label><p class="bad s" role="status">${err || ''}</p><button class="btn p" data-k="ok">Войти</button><button class="btn" data-k="back">Назад</button><p class="m s" style="margin-top:28px">Если нет ни PIN-кода, ни запасного кода, данные открыть нельзя. Можно стереть их и начать заново.</p><button class="lnk2 bad" data-k="wipe">Стереть все данные</button></div>`; }; paint();
    lockEl.onclick = async e => {
      const b = e.target.closest('[data-k]'); if (!b) return; if (b.dataset.k === 'back') return r(null);
      if (b.dataset.k === 'wipe') { lockEl.style.visibility = 'hidden'; const y = await ask('Стереть все данные?', 'Объекты, контакты, фото и журнал удалятся навсегда. Вернуть их сможет только резервная копия с запасным кодом.', 'Стереть'); lockEl.style.visibility = ''; if (!y) return; for (const k of ['objs', 'photos']) await DB.run(k, 'readwrite', s => s.clear()); for (const k of ['lock', 'types', 'floors', 'lv', 'bld', 'wait']) await DB.run('kv', 'readwrite', s => s.delete(k)); return location.reload(); }
      const v = normCode($('#rc').value); b.disabled = true; try { r(await unseal(await passKey(v, LOCK.rs, LOCK.rit), LOCK.rec, 'code')); } catch (x) { paint('Код не подошёл. Проверьте его и введите ещё раз.'); }
    };
  });
}
async function unlock() {                                            // не возвращается, пока данные не открыты
  locked = true; let raw = null, sub = '', byCode = false; if (LOCK.bio) { const p = pad({ title: 'Кентрон 3D закрыт', bio: true, forgot: true, until: LOCK.until }); const f = document.hidden ? null : await Promise.race([bioOpen().then(raw => ({ raw })), p]); if (f && f.raw) raw = f.raw; else if (f && f.pin) { raw = await tryPin(f.pin); if (!raw) sub = 'PIN-код не подошёл'; } else if (f && f.go === 'bio') raw = await bioOpen(); else if (f && f.go === 'forgot') { raw = await forgot(); byCode = !!raw; } }
  while (!raw) { const a = await pad({ title: 'Введите PIN-код', sub, bad: !!sub, bio: !!LOCK.bio, forgot: true, until: LOCK.until }); sub = ''; if (a.go === 'bio') raw = await bioOpen(); else if (a.go === 'forgot') { raw = await forgot(); byCode = !!raw; } else { raw = await tryPin(a.pin); if (!raw) sub = 'PIN-код не подошёл'; } }
  MK = await mainKey(raw); if (byCode) { await wrapPin(LOCK, raw, await newPin(true)); await DB.set('lock', LOCK); }
  busy('Открываю…'); await tick(); if (LOCK.off) await finishOff(); else if (LOCK.dirty) { await recrypt(); delete LOCK.dirty; await DB.set('lock', LOCK); }
  if (S.away) await loadAll(); S.away = false; if (S.map) { settle(); buildCity(); refresh(); } locked = false; hidAt = 0; lockHide();
}
function lockNow() {
  if (!LOCK || locked) return; if (!lockEl.hidden) return location.reload(); locked = true; if (UI.mark) endMark(); if (UI.pick) { UI.pick = null; $('#place').hidden = true; act = {}; bars(); } $('#dlg').hidden = true; $('#view').hidden = true; $('#view').innerHTML = ''; document.activeElement && document.activeElement.blur();
  busy('Кентрон 3D'); if (!(UI.dirtyForm || UI.draw || UI.draft)) { close(); S.away = true; UI.route = null; if (UI.nav) navEnd(); UI.q = ''; S.cat = ''; S.only.clear(); S.tags.clear(); S.objs = []; S.types = []; S.floors = {}; S.lv = {}; S.bld = {}; S.wait = []; MK = null; if (S.map) { settle(); refresh(); } }   // незаконченную форму не теряем
  return unlock();
}
let hidAt = 0; const cover = $('#cover');
document.addEventListener('visibilitychange', () => { if (!LOCK) return; if (document.hidden) { hidAt = Date.now(); cover.hidden = false; } else { if (hidAt && !locked && Date.now() - hidAt >= LOCK.auto * 1000) lockNow(); cover.hidden = true; } });
async function loadAll() {
  S.types = (await getS('types') || []).map(t => TF({ ...t, org: t.org ?? /учебн|школ|вуз|университет|колледж|детск|организац/i.test(t.name) })); S.bld = await getS('bld') || {}; S.wait = await getS('wait') || []; S.floors = await getS('floors') || {}; S.lv = await getS('lv') || {}; const l = []; let bad = 0; for (const r of await DB.run('objs', 'readonly', s => s.getAll())) { try { l.push(await readObj(r)); } catch (e) { bad++; } } S.objs = l; if (bad) toast('Не открылись записи: ' + bad);
}

/* ───────── 11. Запуск ───────── */
function theme() { dark = S.set.theme === 'dark' || (S.set.theme === 'auto' && matchMedia('(prefers-color-scheme:dark)').matches); document.documentElement.dataset.theme = dark ? 'dark' : 'light'; $('meta[name=theme-color]').content = dark ? '#1b171d' : '#efe6dc'; clearSprites(); relabel(); }
matchMedia('(prefers-color-scheme:dark)').addEventListener('change', theme);
const ART = (() => { let s = ''; const b = (x, y, w, h, c) => `<path fill="${c[0]}" d="M${x} ${y}v${-h}l${w} ${w / 2}v${h}z"/><path fill="${c[1]}" d="M${x + w} ${y + w / 2}v${-h}l${w} ${-w / 2}v${h}z"/><path fill="${c[2]}" d="M${x} ${y - h}l${w} ${-w / 2}l${w} ${w / 2}l${-w} ${w / 2}z"/>`; const T = [['#d98f78', '#c27460', '#f3c0a8'], ['#e3a68c', '#cb8670', '#f8d3bd'], ['#cf7f6c', '#b26454', '#eaae97']]; let k = 0; for (let r = 0; r < 8; r++) for (let c = 0; c < 6; c++) { const x = c * 88 - 50 + (r % 2) * 44, y = 118 + r * 24; k = (k * 7 + r * 5 + c * 3 + 1) % 11; s += b(x, y, 34, 18 + k * 9, T[k % 3]); } return `<svg class="art" viewBox="0 0 400 300" preserveAspectRatio="xMidYMid slice" aria-hidden="true"><path fill="#b4574d" d="M0 0h400v300H0z"/><path fill="#f6d9c4" d="M70 96L132 34l22 20 38-36 66 78z"/><path fill="#fff" d="M192 18l-19 18 12 5 8-5 10 7 8-3z"/>${s}</svg>`; })();
function intro(update) {
  const el = $('#intro'), ios = isIOS(), app = isApp();
  const paint = h => { el.innerHTML = ART + `<section>${h}</section>`; el.hidden = false; };
  const load = () => {
    paint(`<h1>Кентрон 3D</h1><p>Карта центра Еревана с объёмными зданиями, вашими объектами и работой без интернета.</p><p class="m">Один раз нужен интернет, чтобы скачать карту.</p><div id="pg"></div><button class="btn p" data-a="go">${update ? 'Обновить карту' : 'Скачать карту'}</button>${update ? '<button class="btn" data-a="no">Отмена</button>' : ''}`);
    act = { no: () => { el.hidden = true; act = {}; }, go: async (v, b) => { b.hidden = true; const say = (s, k) => { $('#pg').innerHTML = `<p aria-live="polite">${esc(s)}</p><progress max="1" value="${k}"></progress>`; };
      try { const m = await downloadMap(say); say('Сохраняю на телефон…', .92); await tick(); await DB.set('map', m); if (navigator.storage && navigator.storage.persist) navigator.storage.persist().catch(() => { }); say('Почти готово…', .97); await tick(); start(m); act = {}; el.hidden = true; hello(); }
      catch (e) { $('#pg').innerHTML = `<p style="color:var(--acc);font-weight:600">${esc(/[а-я]/i.test(e.message) ? e.message : 'Не получилось скачать карту. Проверьте интернет и свободное место, затем попробуйте ещё раз.')}</p>`; b.hidden = false; b.textContent = 'Попробовать ещё раз'; } } };
  };
  if (ios && !app && !update) { paint(`<h1>Установите на экран «Домой»</h1><ol><li>Нажмите «Поделиться» в Safari.</li><li>Выберите «На экран „Домой“».</li><li>Откройте «Кентрон 3D» с нового значка и скачайте карту там.</li></ol><p class="m s">У приложения со значка своя память: карта и объекты из Safari в него не перейдут.</p><button class="btn" data-a="skip">Попробовать в Safari</button>`); act = { skip: load }; } else load();
}
// Организации, которых нет в OpenStreetMap: собраны из открытых источников 23.12.2026. Добавляются поверх карты, скачивать её заново не нужно.
const HOUSES = { '4': [40.189266, 44.520371], '21': [40.18954, 44.52006], '21/7': [40.18895, 44.51995], '21А': [40.189383, 44.519706], '23': [40.189085, 44.519569] };
// Точные места на фасадах: расставлены по снимку пользователя. n… — места из OpenStreetMap (Asador, Mao)
const SPOTS = { 'x-hansfranz': [40.1890823, 44.5199936], 'x-kebablab': [40.1892423, 44.5201888], 'x-bamberg': [40.1893589, 44.5203422], 'x-cincin': [40.1895512, 44.5200953], 'x-idram': [40.189419, 44.5198782], 'x-telcell': [40.1887829, 44.51968], 'n4623357089': [40.1890197, 44.5199172], 'n10948767569': [40.1891529, 44.5200797] };
const EXTRA = [
  ['bamberg', 'Bamberg Yerevan', 'Ресторан', 'a', '4', { q: 'бамберг', d: /bamberg|бамберг/ }],
  ['kebablab', 'Kebab. Lab', 'Быстрое питание', 'a', '21/7', { ph: '+374 95 020200', w: 'https://kebablab.am', q: 'kebab lab кебаб лаб', d: /kebab\.?\s*lab|кебаб лаб/ }],
  ['hansfranz', 'Hans & Franz', 'Ресторан', 'a', '21/7', { ph: '+374 44 000096', q: 'ханс франц fraz hans&franz', d: /hans\s*(&|and)\s*fra/ }],
  ['azura', 'Azura', 'Ресторан', 'a', '21/7', { ph: '+374 44 000096', hr: 'Mo-Su 12:00-00:00', q: 'азура', d: /azura|азура/ }],
  ['jacks', "Jack's Pub", 'Паб', 'a', '21', { ph: '+374 96 808408', q: 'jacks pizza bar джекс', d: /jack.?s\b/ }],
  ['englishplus', 'English +', 'Языковые курсы', 'a', '21', { hr: 'Mo-Sa 09:00-21:00', q: 'english plus курсы английского' }],
  ['realtygroup', 'Realty Group', 'Агентство недвижимости', 'o', '21', {}],
  ['aritour', 'Ari Tour', 'Турагентство', 's', '21', { ph: '+374 77 404050; +374 96 100303', hr: 'Mo-Su 09:00-18:00', q: 'ари тур' }],
  ['haldi', 'Haldi.co', 'Кафе', 'a', '23', { ph: '+374 91 221848', w: 'https://haldico.com', q: 'haldico coffee халдико кофе', d: /haldi|халди|խալդի/ }],
  ['cec', 'Центральная избирательная комиссия РА', 'Госучреждение', 'o', '21А', { w: 'https://www.elections.am', q: 'цик кентронакан ынтракан ԿԸՀ central electoral commission' }],
  ['cincin', 'Cin Cin', 'Бар', 'a', '21', { q: 'чин чин', d: /cin\s?cin/ }],
  ['idram', 'Idram', 'Платёжный терминал', 'o', '21А', { q: 'идрам', d: /idram/, near: 40 }],
  ['telcell', 'Telcell', 'Платёжный терминал', 'o', '', { q: 'телсел', a: '', d: /telcell/, near: 40 }],
];
const kochar = a => /геворг|գևորգ|gevorg/i.test(a) && /коч|քոչ|koch|qoch/i.test(a);
const houseKey = u => String(u || '').toUpperCase().replace(/A/g, 'А').replace(/\s/g, '');
function addExtra(m) {
  const low = v => String(v || '').toLowerCase().replace(/[^\p{L}\p{N}]/gu, ''), used = {}; S.moved = new Map(); const move = (p, id, from) => { const s = SPOTS[id]; if (s && !p.at0) { p.at0 = 1; [p.x, p.y] = toXY(...s); delete p.bid; } if (from) S.moved.set(id, { p, from }); };
  for (const [key, n, k, c, h, more] of EXTRA) {
    const id = 'x-' + key; if (m.p.some(p => p.id === id)) continue;
    const l = m.b.filter(v => !v.of && v.a && kochar(v.a) && houseKey(v.u) === h), s = SPOTS[id], hx = HOUSES[h] ? toXY(...HOUSES[h]) : toXY(...s), gap = v => Math.hypot(v.c[0] - hx[0], v.c[1] - hx[1]), b = l.filter(v => gap(v) < 120).sort((p, q) => gap(p) - gap(q))[0], c0 = l[0] ? l[0].c : hx, c1 = b ? b.c : hx;   // домов с одним номером бывает несколько: берём нужный
    const { q = '', d, near = 150, ...f } = more, i = used[h] = (used[h] || 0) + 1, jx = 3 * Math.cos(i * 2.4), jy = 3 * Math.sin(i * 2.4), from = [c0[0] + jx, c0[1] + jy], at = s ? toXY(...s) : c1;
    const same = m.p.find(p => !/^x-/.test(p.id) && !(p.s > 0) && Math.hypot(p.x - at[0], p.y - at[1]) < near && (low(p.n) === low(n) || (d && d.test(p.q))));
    if (same) { for (const v of ['ph', 'w', 'hr']) if (!same[v] && f[v] && !same.o) same[v] = f[v]; move(same, id, from); continue; }   // место уже есть в OpenStreetMap: второй раз не добавляем
    const o = { id, x: c1[0] + jx, y: c1[1] + jy, n, q: (n + ' ' + q + ' ' + k).toLowerCase(), c, k, a: 'улица Геворга Кочара, ' + h, s: 0, ...f };
    if (b) o.bid = b.id; move(o, id, from); o.g = catOf(k, o.q, c); m.p.push(o);
  }
  for (const p of m.p) if (/^n/.test(p.id) && SPOTS[p.id]) move(p, p.id, [p.x, p.y]);
}
// Организации с моими данными, созданные до этой расстановки, переезжают вместе со своим местом. Те, что я двигал сам, остаются
function moveOwn() {
  if (S.moved) for (const o of S.objs) { const v = o.osm && S.moved.get(o.osm); if (!v || !o.p) continue; const c = toXY(...o.p), d = Math.hypot(c[0] - v.from[0], c[1] - v.from[1]); let ch = false; if (o.osm !== v.p.id && !S.objs.some(q => q.osm === v.p.id)) { o.osm = v.p.id; ch = true; } if (d < 1.5 && Math.hypot(v.p.x - c[0], v.p.y - c[1]) > .5) { o.p = toLL(v.p.x, v.p.y); ch = true; } if (ch) putObj(o).catch(() => { }); }
}
function start(m) {
  S.map = m; navDirty(); UI.route = null; GRID = buildGrid(m.b); m.lm = m.b.filter(b => b.n && !b.of && (b.sp || b.ar > 250)).sort((a, b) => b.sp - a.sp || b.ar - a.ar); S.streetsByRank = [...m.streets].sort((a, b) => a.c - b.c);
  addExtra(m);
  const ids = new Map(m.b.map(b => [b.id, b])), lm = new Set(m.lm); S.inB = new Map(); S.bins = new Map(); const bin = (x, y) => { const k = Math.floor(x / LZ) + ':' + Math.floor(y / LZ); let l = S.bins.get(k); if (!l) S.bins.set(k, l = [[], []]); return l; };
  const nearB = (x, y) => { let r = findAt(m.b, GRID, x, y), bd = 6; if (!r) for (let i = -1; i < 2; i++) for (let j = -1; j < 2; j++) for (const k of GRID.get(Math.floor(x / CELL + i) + ':' + Math.floor(y / CELL + j)) || []) { const b = m.b[k]; if (x < b.x[0] - 6 || x > b.x[2] + 6 || y < b.x[1] - 6 || y > b.x[3] + 6) continue; const q = b.r[0]; for (let n = 0; n < q.length; n += 2) { const d = segDist(x, y, q[n], q[n + 1], q[(n + 2) % q.length], q[(n + 3) % q.length]); if (d < bd) { bd = d; r = b; } } } return r && r.of ? ids.get(r.of) || r : r; }; S.nearB = nearB; S.poi = new Map(m.p.map(p => [p.id, p]));
  for (const p of m.p) { if (p.s) continue; const b = p.bid ? ids.get(p.bid) : nearB(p.x, p.y); if (b) { p.b = b; if (!p.a && !p.o) p.a = b.a; if (b.n === p.n && lm.has(b)) p.dup = 1; let l = S.inB.get(b); if (!l) S.inB.set(b, l = []); l.push(p); } }
  S.big = m.p.filter(p => p.s > 12000 || p.c === 'm'); for (const p of m.p) if (!(p.s > 12000 || p.c === 'm')) bin(p.x, p.y)[0].push(p); for (const b of m.b) if (b.u) bin(b.c[0], b.c[1])[1].push(b);
  settle(); buildGround(); buildCity(); buildShapes(); $('#ui').hidden = false; S.entB = new Map(); for (const [x, y] of m.e || []) { const b = nearB(x, y); if (b) { let l = S.entB.get(b); if (!l) S.entB.set(b, l = []); l.push([x, y]); } } UI.catH = null; chrome(); resize();
}
function settle() {                                                  // расставить организации и мои объекты по домам и этажам
  if (!S.map) return; S.objs.forEach(place); for (const [b, l] of S.inB) b.mf = Math.max(0, ...l.map(p => S.lv[p.id] ?? flo(p.lv) ?? 0)); for (const o of S.objs) if (isO(o) && o.b) o.b.mf = Math.max(o.b.mf || 0, flo(o.floor) || 0);
  for (const p of S.map.p) if (!p.s) seat(p); moveOwn(); S.objs.forEach(place); linkOsm(); FV++; S.maxH = 0; for (const b of S.map.b) S.maxH = Math.max(S.maxH, heightOf(b), b.h + (b.rh || 0));
}
async function hello() {                                             // предложения после обновления: защита, затем свежая карта
  if (!LOCK && CR && !S.set.pinAsk) { const y = await ask('Закрыть данные PIN-кодом?', 'Объекты, контакты, фото и журнал будут зашифрованы. Включить можно и позже, в настройках.', 'Включить', 'Позже'); S.set.pinAsk = 1; saveSet(); if (y) await setupPin(); }
  if (S.map.v !== 4 && navigator.onLine && await ask('Обновить карту?', 'Скачается весь центр: подробности для вашего участка, названия вокруг, дворы, арки и заборы для пеших маршрутов. Ваши объекты останутся на месте.', 'Обновить', 'Позже')) intro(true);
}
(async () => {
  if ('serviceWorker' in navigator) { const had = !!navigator.serviceWorker.controller; navigator.serviceWorker.register('sw.js').catch(() => { }); navigator.serviceWorker.addEventListener('controllerchange', () => { if (had && !UI.draft && !UI.draw) location.reload(); }); }
  resize(); if (!initGL()) { document.body.innerHTML = '<p style="padding:40px 20px">Для трёхмерной карты нужна iOS 15 или новее.</p>'; return; }
  let map; try { await DB.open(); map = await DB.get('map'); Object.assign(S.set, await DB.get('settings')); LOCK = await DB.get('lock') || null; if (LOCK) { S.away = true; busy('Кентрон 3D'); } else await loadAll(); } catch (e) { toast('Память браузера недоступна. Выключите частный доступ.'); }
  theme(); requestAnimationFrame(loop); if (map) start(map); if (LOCK) await unlock(); if (map) { await hello(); loadDoors(); } else intro();
})();
