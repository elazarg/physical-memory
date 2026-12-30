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

// Exercise the whole finite family behind each five-site control. The counts
// are independent of the drawing code. The nonempty stars are the ten single
// edges and five choices of centre times (6 + 4 + 1) larger stars.
function verifyCollections() {
  const display = id => go(slides.findIndex(s=>s.id===id));
  const get = id => document.getElementById(id);
  const set = (id,v) => {
    const r=get(id);
    r.value=v;
    r.dispatchEvent(new Event('input'));
  };
  const check = (p,msg) => { if (!p) throw new Error(msg); };
  const labels = id=>Array.from(get('f-'+id).querySelectorAll('text'),e=>e.textContent);
  const counts = {};
  for (const [name,prefix] of [['marginals','mg'],['matroid','mt']]) {
    display(name);
    const boxes=Array.from(get(name).querySelectorAll('input[type=checkbox]'));
    check(boxes.length===10,name+' pair menu');
    const initial=boxes.map(b=>b.checked), seen=[];
    for(let mask=0;mask<1024;mask++) {
      boxes.forEach((b,i)=>b.checked=!!(mask & (1<<i)));
      boxes[0].dispatchEvent(new Event('input'));
      const n=boxes.filter(b=>b.checked).length;
      check(get('f-'+name).querySelectorAll('line.sig').length===n,name+' pair count at '+mask);
      const l=labels(name);
      if(prefix==='mg') {
        check(l.includes(n+' uniform pair'+(n===1?'':'s')+' out of ten'),name+' uniform pairs at '+mask);
      } else {
        const rate=l.find(t=>t.startsWith('Maximum rate ')).split(' ').at(-1);
        counts[rate]=(counts[rate]||0)+1;
        seen.push(rate==='5/3'?5/3:+rate);
        for(let i=0;i<10;i++) if(mask&(1<<i))
          check(seen[mask]<=seen[mask^(1<<i)],'extra requirement raises rate at '+mask);
      }
    }
    boxes.forEach((b,i)=>b.checked=initial[i]);
    boxes[0].dispatchEvent(new Event('input'));
  }
  check(counts[3]===1 && counts[2]===65 && counts['5/3']===10 && counts[1]===948,'pair classifications');
  display('sources');
  const triples=Array.from(get('sources').querySelectorAll('.pairchoices input'));
  const saved=triples.map(b=>b.checked);
  check(triples.length===10 && new Set(triples.map(b=>b.id)).size===10,'triple menu');
  for(let mask=0;mask<1024;mask++) {
    triples.forEach((b,i)=>b.checked=!!(mask & (1<<i)));
    triples[0].dispatchEvent(new Event('input'));
    const complements=triples.filter(b=>b.checked).map(b=>[...'12345'].filter(x=>!b.id.includes(x)));
    const covers=complements.some(p=>complements.some(q=>q.every(x=>!p.includes(x))));
    const cost=labels('sources').at(-1);
    check(cost===(covers?'8 bits':'9 bits'),'price with triples at '+mask);
  }
  triples.forEach((b,i)=>b.checked=saved[i]);
  for(const [box,cost] of [['four',7],['five',5],['four',5],['five',8]]){
    get('sc-'+box).click();
    check(labels('sources').at(-1)===cost+' bits','price with a source of size '+box);
  }
  display('labels');
  const lc=Array.from(get('labels').querySelectorAll('.pairchoices input'));
  for(const tri of [false,true]){
    get(tri?'lc-tri':'lc-cross').click();
    for(let mask=0;mask<64;mask++){
      lc.forEach((x,i)=>x.checked=!!(mask&(1<<i)));
      lc[0].dispatchEvent(new Event('input'));
      const a=lc.slice(0,3).filter(x=>x.checked).length, b=lc.slice(3).filter(x=>x.checked).length;
      const matching=lc.slice(0,3).filter((x,i)=>x.checked&&lc[i+3].checked).length;
      const hits=tri?(a*(a-1)+b*(b-1))/2+matching:a*b;
      check(get('f-labels').querySelectorAll('.lc-line').length===9,'source line count');
      check(get('f-labels').querySelectorAll('.lc-clash').length===hits,'graph conflicts at '+mask);
      const l=labels('labels');
      check(l.at(-3)===(hits?hits+' conflict'+(hits===1?'':'s'):(30-a-b)+' bits') && l.at(-1)===(tri?'28 bits':'27 bits'),'cost comparison at '+mask);
    }
    get('lc-best').click();
    check(labels('labels').at(-3)===labels('labels').at(-1),'a largest independent set');
  }
  get('lc-cross').click();
  get('lc-best').click();
  display('switches');
  for(const common of [false,true]){
    get(common?'sw-joint':'sw-pairs').click();
    for(const s of ['none','AB','AC','BC']){
      get('sw-'+s).click();
      for(let mask=0;mask<8;mask++){
        const [a,b,c]=[1,2,4].map(m=>+(!!(mask&m)));
        [...'ABC'].forEach((id,i)=>get('sw-'+id).checked=!!(mask&(1<<i)));
        get('sw-C').dispatchEvent(new Event('input'));
        const l=labels('switches');
        const answer={none:[1^a^c,b^c],AB:[a,b],AC:[a,a^c],BC:[b^c,b]}[s];
        check(l.at(-1)===answer.join('') && l[1]===(common?'4 bits':'5 bits'),'switches '+s+' '+mask);
        check(get('f-switches').querySelectorAll('rect').length===(common?1:3),'source count for switches');
      }
    }
  }
  get('sw-B').click();
  get('sw-pairs').click();
  get('sw-AC').click();
  display('private');
  for(const one of [false,true]){
    get(one?'pv-one':'pv-many').click();
    for(let mask=0;mask<8;mask++){
      ['AD','AC','BD'].forEach((pair,i)=>get('pv-'+pair).checked=!!(mask&(1<<i)));
      get('pv-AC').dispatchEvent(new Event('input'));
      const extra=[...mask.toString(2)].filter(c=>c==='1').length;
      const higher=[0,0,3,4,3,4,4,4][mask];
      const l=labels('private');
      check(get('f-private').querySelectorAll('.pv-edge').length===3+extra,'allowed switch pairs');
      check(l.filter(s=>s.endsWith('1½')).length===higher,'triangle charge at '+mask);
      check(l.at(-1)===((one?6:7)+higher/2)+' bits','private total at '+mask);
    }
  }
  get('pv-BD').click();
  display('linking');
  for (const [id,expected] of [['x',[2,2,1]],['y',[2,1,2]],['z',[1,2,2]],['double',[4,4,4]]]){
    get('lk-'+id).click();
    const values=labels('linking').filter(s=>s.includes(' of '));
    check(values.join()===expected.map(n=>n+' of '+Math.max(...expected)).join(),'pentagon '+id);
    check(get('f-linking').querySelectorAll('circle').length===12,'pentagon teams '+id);
  }
  get('lk-x').click();
  display('widths');
  for(const [mode, expected] of [['scalar',154],['block',155]]) {
    get('wd-'+mode).click();
    check(get('wd-result').textContent.startsWith(expected+' of 155'), 'width tests '+mode);
    const panel=get('f-widths');
    check(panel.querySelectorAll('rect').length===60, 'width table '+mode);
    check(panel.querySelectorAll('rect.cell').length===(mode==='scalar'?24:36), 'recovered bits '+mode);
  }
  get('wd-scalar').click();
  display('sums');
  for(let mask=0;mask<8;mask++) {
    ['sm-a','sm-b','sm-c'].forEach((s,i)=>get(s).checked=!!(mask&(1<<i)));
    get('sm-a').dispatchEvent(new Event('input'));
    const l=labels('sums'), valid=mask===0 || mask===7;
    check(valid===(l.at(-1)==='Both sums even'),'two-sum promise at '+mask);
    if(valid) check(l.at(-2)==='(2, 0)','remainder after simultaneous switch');
  }
  for(const s of ['sm-a','sm-b','sm-c']) get(s).click();
  display('parity');
  for(const value of [8500,8535,8536,8550,8551,8552,8600,8601,9200,10000]){
    set('bp-success',value);
    const l=labels('parity');
    const expected=a=>(100*Math.max(.5,1-2*a*(1-value/10000))).toFixed(2)+'%';
    check(l.at(-3)===expected(1+Math.SQRT1_2),'parity guarantee at '+value);
    check(l.at(-1)===expected(1.7261689777249074),'four-party guarantee at '+value);
  }
  set('bp-success',8550);
  display('majority');
  const signs=Array.from(get('majority').querySelectorAll('.pairchoices input'));
  const old=signs.map(x=>x.checked);
  const kept=()=>Array.from(get('f-majority').querySelectorAll('.vt-kept'),v=>v.textContent);
  let ties=0;
  check(signs.length===6,'majority menu');
  for(let mask=0;mask<64;mask++){
    signs.forEach((b,i)=>b.checked=!!(mask&(1<<i)));
    signs[0].dispatchEvent(new Event('input'));
    const tie=signs.filter(b=>b.checked).length===3;
    if(tie) ties++;
    const data=kept(), votes=()=>Array.from(get('f-majority').querySelectorAll('text.siteletter')).filter((v,i)=>i%2).map(v=>v.textContent);
    const before=votes();
    check(data.length===6 && before.length===6 && new Set(before).size===(tie?2:1),'votes at '+mask);
    check(labels('majority').at(-1)===(tie?'Tie':'All agree'),'tie at '+mask);
    get('vt-flip').click();
    check(data.join('|')===kept().join('|') && votes().every((v,i)=>v!==before[i]),'sign reversal at '+mask);
  }
  check(ties===20,'central binomial loss');
  signs.forEach((b,i)=>b.checked=old[i]);
  signs[0].dispatchEvent(new Event('input'));
  display('algebraic');
  for(const arrived of [false,true]){
    const arrival=get('gt-after');
    if(arrival.checked!==arrived) arrival.click();
    for(let a=1;a<=3;a++) for(let b=1;b<=3;b++){
      set('gt-a',a); set('gt-b',b);
      const outcome=labels('algebraic').at(-1);
      check(outcome===(!arrived?'1/2':a===b?'Keep both qubits as they are':'Correct both qubits'),'gate correction '+a+' '+b);
      const prob=Array.from(get('f-algebraic').querySelectorAll('.gt-prob'),e=>e.textContent);
      check(prob.length===9 && prob.every((v,i)=>v===(i%4===0?'1/6':'1/12')),'gate probabilities');
      check(get('f-algebraic').querySelectorAll('rect.shade').length===(arrived?1:3),'gate visible alternatives');
    }
  }
  set('gt-a',2); set('gt-b',3);
  display('precision');
  for(let L=4;L<=16;L++){
    set('pc-index',L);
    const bars=[...get('f-precision').querySelectorAll('.pc-bar')];
    check(bars.length===Math.min(6,L),'index groups at '+L);
    check(bars.reduce((s,b)=>s+Number(b.getAttribute('width')),0)===504,'probability total at '+L);
    const l=labels('precision');
    check(l.at(-3)===String(25*L) && l.at(-1)==='1/'+(25*2**(L-2)),'finite precision at '+L);
  }
  get('pc-infinite').click();
  check(get('pc-index').disabled && labels('precision').at(-1)==='0','exact countable rotation');
  get('pc-infinite').click();
  set('pc-index',6);
  display('seven');
  for(const [rule,n,row] of [['any',21,'3,16,2,8'],['arc',7,'4,16,4,16']]) {
    get('sv-'+rule).click();
    const groups=new Set();
    for(let i=1;i<=n;i++) {
      set('sv-index',i);
      const l=labels('seven'), picked=l.filter(x=>/^\d+$/.test(x));
      const group=l.find(x=>x.startsWith('Group ')).split('·')[1].replaceAll(' ','');
      groups.add(group);
      check(picked.join(',')===row && group.length===5,rule+' group '+i);
      if(rule==='arc') {
        const omitted=[...'ABCDEFG'].filter(x=>!group.includes(x)).join('');
        check(omitted==='AG' || 'ABCDEFG'.includes(omitted),'missing arc '+i);
      }
    }
    check(groups.size===n,rule+' duplicate groups');
  }
  display('erasures');
  for(let n=3;n<=16;n++) {
    set('er-n',n);
    for(let D=2;D<=3;D++) {
      get('er-three').checked=D===3;
      for(let b=1;b<=n/2;b++) {
        set('er-b',b);
        for(let start=1;start<=n;start++) {
          set('er-first',start);
          const circles=get('f-erasures').querySelectorAll('circle');
          const colours=Array.from(circles).slice(0,n).map(e=>e.getAttribute('class'));
          for(let j=0;j<n;j++) check(colours[(start+j-1)%n]===(j<b?'w':j<2*b?'r':'cell'),'arc partition');
          const last=labels('erasures').at(-1);
          check(D===2 && b===1 && n%2 ? last.endsWith('is impossible') :
              last.endsWith('= '+(D**(n-2*b)).toLocaleString('en')),'arc capacity');
        }
      }
    }
  }
  display('threshold');
  for(let q=0;q<=100;q+=4) {
    set('th-qubits',q);
    for(const v of [0,49+q/4,50+q/4,51+q/4,100]) {
      set('th-test',v);
      const verdict=get('th-result').textContent;
      check(verdict.startsWith(4*v<200+q?'Positive rate':4*v===200+q?'Rate zero,':'Rate zero.'),'threshold '+q+' '+v);
    }
  }
  return true;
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
    if (!skin && w===1280 && !await t.run(`(${verifyCollections})()`)) problems.push('collection controls failed');
    for (const e of t.errors) problems.push(`${where}: ${e}`); t.close(); } };
  await Promise.all([work(), work(), work(), work()]);
  for (const p of problems) console.log(p);
  console.log(`${slides.length} slides, ${problems.length ? problems.length + ' problems' : 'no problems'}`);
  quit(problems.length ? 1 : 0);
}
