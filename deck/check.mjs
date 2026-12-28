// Checks and screenshots of the slides. See README.md in this folder.
//   node deck/check.mjs                  every slide at five window sizes and in two themes
//   node deck/check.mjs --list           number, id and title of each slide (needs no browser)
//   node deck/check.mjs --shot tides [--skin night] [--size 1280x640] [--out file.png]
//   node deck/check.mjs --shot nine,line,all --out folder   several slides at once, or all of them
import {spawn} from 'node:child_process';
import {existsSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync} from 'node:fs';
import {homedir, tmpdir} from 'node:os';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath, pathToFileURL} from 'node:url';

const here = dirname(fileURLToPath(import.meta.url)), args = process.argv.slice(2);
const opt = (name, other) => args.includes(name) ? args[args.indexOf(name) + 1] : other;
const html = readFileSync(join(here, 'index.html'), 'utf8'), problems = [];

// --- without a browser
const slides = [...html.matchAll(/(<section id="([^"]+)"[^>]*? data-part="([^"]+)"[^>]*>)([\s\S]*?)<\/section>/g)]
  .map(([, tag, id, part, body], i) => ({n: i + 1, id, tag, part, body, title: /<h[12][^>]*>([\s\S]*?)<\/h[12]>/.exec(body)?.[1].replace(/<[^>]*>/g, '')}));
if (args.includes('--list')) {
  for (const s of slides) console.log(String(s.n).padStart(2), s.part.padEnd(14), s.id.padEnd(12), s.title);
  process.exit();
}
if (slides.length !== html.split('<section ').length - 1) problems.push('a section has no id or no data-part');
const ids = [...html.matchAll(/\bid="([^"]+)"/g)].map(m => m[1]), twice = ids.filter((x, i) => ids.indexOf(x) !== i);
if (twice.length) problems.push('ids used twice: ' + twice.join(' '));
for (const [, id] of html.matchAll(/class="to" href="#([^"]+)"/g)) if (!slides.some(s => s.id === id)) problems.push('link to a missing slide: ' + id);

// The order: the talk comes first, explains every word (dfn) before it is used, and points only backwards.
// The overview "In short" may use words that the later parts explain in full.
const at = id => slides.findIndex(s => s.id === id), further = s => ['Further', 'Reference'].includes(s.part);
const talk = slides.filter(s => !further(s)), words = s => s.body.replace(/<svg[\s\S]*?<\/svg>|<[^>]*>/g, ' ').replace(/\s+/g, ' ');
slides.forEach((s, i) => {
  if (further(s) !== i >= talk.length) problems.push('a slide of the talk after the further slides: ' + s.id);
  for (const id of (/data-needs="([^"]*)"/.exec(s.tag)?.[1] ?? '').split(' ').filter(Boolean)) if (at(id) < 0 || at(id) >= i) problems.push(`${s.id} builds on ${id}, which does not come earlier`);
  for (const [, w] of s.body.matchAll(/<dfn>([^<]*)<\/dfn>/g)) for (const t of slides.slice(0, i)) if ((t.part !== 'In short' || s.part === t.part) && RegExp(`\\b${w}`, 'i').test(words(t))) problems.push(`"${w}" is explained on ${s.id} and used before, on ${t.id}`);
  if (!further(s) && s.part !== 'Summary') for (const [, id] of s.body.matchAll(/class="to" href="#([^"]+)"/g)) if (at(id) >= i) problems.push(`${s.id} points ahead to ${id}`);
});

// --- with a browser: set CHROME, or install Playwright's headless shell
function chrome() {
  if (process.env.CHROME) return process.env.CHROME;
  const cache = join(homedir(), '.cache/ms-playwright');
  for (const d of existsSync(cache) ? readdirSync(cache).sort().reverse() : []) {
    const p = join(cache, d, 'chrome-headless-shell-linux64/chrome-headless-shell');
    if (existsSync(p)) return p;
  }
  console.error('No browser found. Set CHROME to a Chrome or Chromium program.'); process.exit(2);
}
const profile = mkdtempSync(join(tmpdir(), 'deck-'));
const browser = spawn(chrome(), ['--headless', '--no-sandbox', '--remote-debugging-port=0', '--user-data-dir=' + profile, 'about:blank']);
const quit = code => { browser.once('exit', () => { rmSync(profile, {recursive: true, force: true, maxRetries: 5, retryDelay: 100}); process.exit(code); }); browser.kill(); };
process.on('exit', () => browser.kill());
const host = await new Promise(ok => browser.stderr.on('data', d => { const m = /ws:\/\/([^/]+)\//.exec(d); if (m) ok(m[1]); }));

async function open(width, height, skin) { // a tab showing the deck
  const tab = await (await fetch(`http://${host}/json/new?about:blank`, {method: 'PUT'})).json();
  const ws = new WebSocket(tab.webSocketDebuggerUrl), waiting = {}, errors = []; let n = 0;
  await new Promise(ok => ws.onopen = ok);
  ws.onmessage = e => { const m = JSON.parse(e.data); if (m.id) { waiting[m.id](m.result ?? {}); delete waiting[m.id]; }
    else if (m.method === 'Runtime.exceptionThrown') errors.push(m.params.exceptionDetails.exception?.description ?? m.params.exceptionDetails.text); };
  const send = (method, params = {}) => new Promise(ok => { waiting[++n] = ok; ws.send(JSON.stringify({id: n, method, params})); });
  const run = async expression => { const r = await send('Runtime.evaluate', {expression, returnByValue: true, awaitPromise: true});
    if (!r.exceptionDetails) return r.result?.value; errors.push(r.exceptionDetails.exception?.description ?? r.exceptionDetails.text); };
  await send('Runtime.enable'); await send('Page.enable');
  await send('Emulation.setDeviceMetricsOverride', {width, height, deviceScaleFactor: 1, mobile: width < 600});
  await send('Page.addScriptToEvaluateOnNewDocument', {source: `new MutationObserver((_, o) => { if (document.documentElement) { ${skin ? `document.documentElement.dataset.skin = '${skin}';` : ''} o.disconnect(); } }).observe(document, {childList: true})`});
  await send('Page.navigate', {url: pathToFileURL(join(here, 'index.html')).href});
  for (let i = 0; i < 100 && !await run(`document.readyState === 'complete' && typeof slides === 'object'`); i++) await new Promise(ok => setTimeout(ok, 100));
  errors.length = 0; // the page may not have existed yet
  await run('document.fonts.ready.then(() => 1)');
  return {send, run, errors, close: () => ws.close()};
}

if (args.includes('--shot')) {
  const ids = opt('--shot') === 'all' ? slides.map(s => s.id) : opt('--shot').split(','), [w, h] = opt('--size', '1440x800').split('x').map(Number);
  const out = resolve(opt('--out', ids.length > 1 ? tmpdir() : join(tmpdir(), `deck-${ids[0]}.png`))), wrong = ids.filter(id => at(id) < 0);
  if (wrong.length) { console.error('No slide ' + wrong.join(' ') + '. See --list.'); quit(2); }
  else { const t = await open(w, h, opt('--skin'));
    for (const id of ids) { await t.run(`go(${at(id)})`); await new Promise(ok => setTimeout(ok, 200)); const file = ids.length > 1 ? join(out, String(at(id) + 1).padStart(2, '0') + '-' + id + '.png') : out;
      writeFileSync(file, Buffer.from((await t.send('Page.captureScreenshot', {format: 'png'})).data, 'base64')); console.log(file); }
    for (const e of t.errors) console.log(e); quit(t.errors.length ? 1 : 0); }
} else {
  // Move every slider and press the buttons of a slide, then measure it.
  const measure = async i => {
    go(i); const s = slides[i], out = [], one = innerWidth < 760;
    for (const r of s.querySelectorAll('input[type=range]')) { const v = r.value; for (const x of [r.min, r.max, (+r.min + +r.max) / 2, v]) { r.value = x; r.dispatchEvent(new Event('input')); } }
    fit();
    if (!one && s.scrollHeight > s.clientHeight + 1) out.push(`${s.scrollHeight - s.clientHeight} px too tall`);
    if (document.documentElement.scrollWidth > innerWidth) out.push('too wide');
    for (const g of s.querySelectorAll('svg')) { const B = g.getBoundingClientRect(); for (const e of g.querySelectorAll('text')) { const q = e.getBoundingClientRect();
      if (q.width && (q.left < B.left - 1 || q.right > B.right + 1 || q.top < B.top - 1 || q.bottom > B.bottom + 1)) out.push('label outside its figure: ' + e.textContent); } }
    const f = s.querySelector('.src'); if (f && !one) for (const e of f.querySelectorAll('.known, .new, .sur')) if (e.nextElementSibling.getBoundingClientRect().height > 1.5 * parseFloat(getComputedStyle(f).lineHeight)) out.push('footer line wraps: ' + e.textContent);
    for (const a of s.querySelectorAll('a.to')) if (slides[+a.textContent.slice(6) - 1]?.id !== a.hash.slice(1)) out.push('wrong slide number: ' + a.textContent);
    for (const b of s.querySelectorAll('.controls button')) b.click();
    document.querySelectorAll('dialog[open]').forEach(d => d.close());
    return out;
  };
  const jobs = ['', 'lecture'].flatMap(skin => [[1280, 640], [1440, 800], [1000, 700], [1920, 960], [390, 800]].map(size => [skin, size]));
  const work = async () => { for (let j; (j = jobs.shift());) { const [skin, [w, h]] = j, t = await open(w, h, skin), where = `${skin || 'paper'} ${w}x${h}`;
    for (const s of slides) for (const p of await t.run(`(${measure})(${s.n - 1})`) ?? ['not measured']) problems.push(`${where} slide ${s.n} ${s.id}: ${p}`);
    for (const e of t.errors) problems.push(`${where}: ${e}`); t.close(); } };
  await Promise.all([work(), work(), work(), work()]);
  for (const p of problems) console.log(p);
  console.log(`${slides.length} slides, ${problems.length ? problems.length + ' problems' : 'no problems'}`);
  quit(problems.length ? 1 : 0);
}
