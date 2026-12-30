// Figures for the slides. Read values come from simulate(), never from a drawing.
const $ = s => document.querySelector(s), NS = 'http://www.w3.org/2000/svg';
const fmt = (x, n = 1) => x.toFixed(n);

function simulate(ops, delay) {
  // ops: {th, t, k: 'W'|'R', loc, v}. A write lands after delay(th, loc). A read sees the last
  // landing at least delay(loc, th) old, or the thread's own latest pending write.
  const W = ops.filter(o => o.k === 'W').map(o => ({...o, land: o.t + delay(o.th, o.loc)}));
  return ops.map(o => {
    if (o.k === 'W') return null;
    const view = o.t - delay(o.loc, o.th);
    let best = null;
    for (const w of W)
      if (w.loc === o.loc && (w.land <= view + 1e-12 || (w.th === o.th && w.t < o.t)) && (!best || w.land > best.land)) best = w;
    return best ? best.v : 0;
  });
}
const op = (th, t, k, loc, v) => ({th, t, k, loc, v});

// Put one part of a wide drawing at the top of each text column.
function panes(id, f, centres, w, h) {
  document.querySelectorAll(id + ' .pane').forEach((p, i) => { const g = f.svg.cloneNode(true); g.setAttribute('viewBox', `${centres[i] - w / 2} 0 ${w} ${h}`);
    g.innerHTML = g.innerHTML.replaceAll(f.id + '-', f.id + '-' + i + '-'); g.querySelectorAll('text').forEach(t => Math.abs(t.getAttribute('x') - centres[i]) > w / 2 && t.remove());
    const id = `${f.id}-cut${i}`; g.insertAdjacentHTML('afterbegin', `<clipPath id="${id}"><rect x="${centres[i] - w / 2}" y="0" width="${w}" height="${h}"/></clipPath>`); g.lastElementChild.setAttribute('clip-path', `url(#${id})`); p.append(g); });
}

class Fig {
  constructor(sel, w, h, label) {
    this.w = w; this.h = h;
    this.svg = document.createElementNS(NS, 'svg');
    this.svg.setAttribute('viewBox', `0 0 ${w} ${h}`);
    this.svg.setAttribute('role', 'img'); this.svg.setAttribute('aria-label', label);
    if (sel.append) { sel.append(this.svg); sel = '#pane' + w + h; } else $(sel).append(this.svg);
    this.raw('defs', {}, null).innerHTML = ['sig', 'rd', 'long', 'ink'].map(c =>
      `<marker id="${sel.slice(1)}-${c}" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M0 0L10 5L0 10z" style="fill:var(--${c})"/></marker>`).join('');
    this.id = sel.slice(1);
    this.g = this.raw('g', {}, null);
  }
  raw(tag, at, parent) {
    const e = document.createElementNS(NS, tag);
    for (const k in at) e.setAttribute(k, at[k]);
    (parent || this.svg).append(e); return e;
  }
  clear() { this.g.replaceChildren(); return this; }
  add(tag, at) { return this.raw(tag, at, this.g); }
  line(x1, y1, x2, y2, c = 'ax', head) {
    return this.add('line', {x1, y1, x2, y2, class: c, ...(head ? {'marker-end': `url(#${this.id}-${head})`} : {})});
  }
  path(d, c, head) { return this.add('path', {d, class: c, ...(head ? {'marker-end': `url(#${this.id}-${head})`} : {})}); }
  poly(pts, c, close) { return this.path('M' + pts.map(p => p.map(v => v.toFixed(2)).join(' ')).join('L') + (close ? 'Z' : ''), c); }
  dot(cx, cy, r = 6, c = 'tc') { return this.add('circle', {cx, cy, r, class: c}); }
  box(x, y, s = 16, c = 'cell') { return this.add('rect', {x: x - s / 2, y: y - s / 2, width: s, height: s, rx: 2, class: c}); }
  text(x, y, t, c = '', anchor = 'middle') {
    const e = this.add('text', {x, y, class: c, 'text-anchor': anchor}); e.textContent = t; return e;
  }
}
function draggable(fig, get, set) {      // get(): [[x, y], ...] in svg units
  let k = -1;
  const at = e => { const p = new DOMPoint(e.clientX, e.clientY).matrixTransform(fig.svg.getScreenCTM().inverse()); return [p.x, p.y]; };
  fig.svg.addEventListener('pointerdown', e => {
    const [x, y] = at(e); let best = 34;
    get().forEach((p, i) => { const d = Math.hypot(p[0] - x, p[1] - y); if (d < best) { best = d; k = i; } });
    if (k >= 0) { fig.svg.setPointerCapture(e.pointerId); e.preventDefault(); }
  });
  fig.svg.addEventListener('pointermove', e => { if (k >= 0) set(k, ...at(e)); });
  for (const ev of ['pointerup', 'pointercancel']) fig.svg.addEventListener(ev, () => k = -1);
}
const val = id => +$('#' + id).value;
const on = (ids, f) => { ids.forEach(i => $('#' + i).addEventListener('input', f)); f(); };
const clamp = (x, a, b) => Math.max(a, Math.min(b, x));

const SEVENTEEN = ['Wy1 Wx1 Rx2 Wx3 Ry2 Rz0', 'Wz2 Rx1 Wx2 Rx3 Rz3 Ry0', 'Wz1 Wy2 Rx1 Rz2 Wz3'];
// The two graph experiments use the same five labelled sites.
function pairExperiment(id, prefix, draw) {
  const f = new Fig('#f-'+id,470,385, id==='matroid'
    ? 'Chosen pairs of sites that can be lost and the optimum rate'
    : 'Pairs of sites prescribed to have a maximally mixed joint state');
  const result = $('#'+prefix+'-result'), labs = [...'ABCDE'];
  $('#f-'+id).append(result);
  const pairs = labs.flatMap((a,i)=>labs.slice(i+1).map(b=>a+b));
  const coord = (x,r=120) => {
    const a = labs.indexOf(x)*2*Math.PI/5;
    return [235+r*Math.sin(a),151-r*Math.cos(a)];
  };
  on(pairs.map(p=>prefix+'-'+p),()=>{
    const selected = pairs.filter(p=>$('#'+prefix+'-'+p).checked);
    f.clear();
    const highlight = draw(f, result, selected, labs);
    for (const [a,b] of selected) f.line(...coord(a), ...coord(b), 'sig');
    for (const x of labs) {
      const [u,v] = coord(x);
      f.dot(u,v,19,highlight.includes(x)?'w':'cell');
      f.text(u,v+5,x,'siteletter');
    }
  });
}
const init = {
  sources() {
    const f = new Fig('#f-sources',470,390,'Quantum sources that suffice for the minimum number of transmitted bits');
    const result = $('#sc-result'), labs = [...'12345'];
    $('#f-sources').append(result);
    const triples = Array.from(document.querySelectorAll('#sources .pairchoices input'),x=>x.id.slice(3));
    const coord = x => {
      const a = (Number(x)-3)*2*Math.PI/5;
      return [235+131*Math.sin(a),158-126*Math.cos(a)];
    };
    on([...triples,'four','five'].map(t=>'sc-'+t),()=>{
      const selected = triples.filter(t=>$('#sc-'+t).checked);
      const two = selected.flatMap(x=>selected.map(y=>[x,y])).find(([x,y])=>new Set(x+y).size===5);
      const show = $('#sc-five').checked ? ['12345'] : $('#sc-four').checked ? ['1234'] : two || selected;
      const price = $('#sc-five').checked ? 5 : $('#sc-four').checked ? 7 : two ? 8 : 9;
      f.clear();
      labs.forEach((x,i)=>labs.slice(i+1).forEach(y=>f.line(...coord(x),...coord(y),'ax')));
      show.forEach((source,i)=>{
        const colour=price===8 && i===1?'rd':price===9?'long':'sig';
        const region=f.poly([...source].map(coord),'sig',true);
        region.style.cssText='fill:var(--'+colour+');fill-opacity:0.1;stroke:var(--'+colour+');stroke-width:3';
      });
      for(const x of labs) {
        const [u,v]=coord(x);
        f.dot(u,v,19,'cell');
        f.text(u,v+5,x,'siteletter');
      }
      const key=price===9 ? show.length ? 'No two triples cover the labs' : 'Only pairs'
        : 'Use '+show.join(' and ')+(price===7?' and a pair to 5':'');
      f.text(235,312,key);
      f.line(8,329,462,329);
      f.text(20,361,'Minimum sent','','start');
      f.text(444,361,price+' bits','w','end');
      result.textContent = ({
        5:'One source serves every lab. Each can send just one bit.',
        7:'A source misses only one lab. Any pair reaching that lab completes the network.',
        8:'The two highlighted triples meet at lab '+(two ? [...two[0]].find(x=>two[1].includes(x)) : '')+'. Together they serve all five labs.',
        9:'With just shared classical randomness the cost is also nine bits.'
      })[price];
    });
  },
  labels() {
    const f=new Fig('#f-labels',470,386,'Six numbered labs and nine lines. Every line represents another lab.');
    const result=$('#lc-result'), labs=[1,2,3,4,5,6], ids=labs.map(v=>'lc-'+v);
    $('#f-labels').append(result);
    const pos=v=>[71+164*((v-1)%3),v<=3?79:232];
    const edges=()=>$('#lc-tri').checked?['12','23','13','45','56','46','14','25','36']:
      ['14','15','16','24','25','26','34','35','36'];
    const chosen=()=>labs.filter(v=>$('#lc-'+v).checked);
    const conflicts=(set,pairs)=>pairs.filter(([a,b])=>set.includes(+a)&&set.includes(+b));
    const best=pairs=>{
      let answer=[];
      for(let mask=1;mask<64;mask++){
        const set=labs.filter(v=>mask & (1<<(v-1)));
        if(set.length>answer.length && !conflicts(set,pairs).length) answer=set;
      }
      return answer;
    };
    const draw=()=>{
      const set=chosen(), pairs=edges(), bad=conflicts(set,pairs), alpha=best(pairs).length;
      f.clear();
      for(const pair of pairs.slice().sort((a,b)=>Number(bad.includes(a))-Number(bad.includes(b)))){
        const [a,b]=[...pair].map(Number), [x,y]=pos(a), [u,v]=pos(b);
        const arc=y===v&&b-a===2;
        const line=arc?f.path('M'+x+' '+y+'Q235 '+(a===1?-45:356)+' '+u+' '+v,'rd'):f.line(x,y,u,v,'rd');
        line.classList.add('lc-line');
        if(bad.includes(pair)){
          line.setAttribute('class','lc-line lc-clash sig');
        }
      }
      for(const v of labs){
        const [x,y]=pos(v);
        const dot=f.dot(x,y,22,set.includes(v)?'cell':'lc-off');
        dot.classList.add('lc-pick');
        const txt=f.text(x,y+6,v,set.includes(v)?'siteletter':'');
        txt.style.pointerEvents='none';
        dot.addEventListener('click',()=>$('#lc-'+v).click());
      }
      f.line(12,307,458,307);
      f.text(12,339,'Your choice','','start');
      f.text(456,339,bad.length?bad.length+' conflict'+(bad.length===1?'':'s'):(30-set.length)+' bits',bad.length?'w':'','end');
      f.text(12,374,'Minimum sent','','start');
      f.text(456,374,(30-alpha)+' bits','w','end');
      result.textContent=bad.length?'Check the line between '+bad[0][0]+' and '+bad[0][1]+'. Pick at most one of its ends.':
        set.length===alpha?($('#lc-tri').checked?'Each triangle allows just one number. Picking one from each can save two bits.':'All three in one row work. Every number in the other row touches them.'):'No conflicts. Can a different choice save '+alpha+' bits?';
    };
    on([...ids,'lc-cross','lc-tri'],draw);
    $('#lc-best').addEventListener('click',()=>{
      const set=best(edges());
      labs.forEach(v=>$('#lc-'+v).checked=set.includes(v));
      draw();
    });
  },
  sums() {
    const f = new Fig('#f-sums',470,382,'Two possible masked inputs at each site and both sums modulo four');
    const result = $('#sm-result'), ids = ['sm-a','sm-b','sm-c'];
    $('#f-sums').append(result);
    const original = [[0,0],[1,1],[1,3]], constants = [[1,0],[0,1],[3,3]];
    const pair = v=>'('+v.join(', ')+')';
    on(ids,()=>{
      const total = [0,0];
      f.clear();
      f.text(10,25,'Lab','','start');
      f.text(213,25,'Same three-bit word');
      f.text(401,25,'Counted');
      f.line(8,43,462,43);
      ids.forEach((id,i)=>{
        const y = 82+69*i, k=+$('#'+id).checked;
        const options = [original[i],original[i].map((v,j)=>(constants[i][j]+4-v)%4)];
        f.dot(29,y,18,'cell');
        f.text(29,y+5,'ABC'[i],'siteletter');
        f.line(196,y,230,y,'ax');
        options.forEach((x,j)=>{
          const u=145+136*j;
          f.add('rect',{x:u-47,y:y-21,width:94,height:42,rx:7,class:j===k?'shade':'ax'});
          f.text(u,y+6,pair(x),j===k?'w':'s');
        });
        f.text(401,y+6,pair(options[k]),'w');
        total.forEach((v,j)=>total[j]+=options[k][j]);
      });
      const mod=total.map(t=>t%4), good=mod.every(t=>!(t%2));
      f.line(8,260,462,260);
      f.text(12,293,'Sums','','start'); f.text(401,293,pair(total));
      f.text(12,327,'Remainders modulo four','','start'); f.text(401,327,pair(mod),good?'r':'w');
      f.text(235,370,good?'Both sums even':'An odd sum rules this out',good?'r':'w');
      result.textContent=good?'The answers are 2 and 0. Only switching all three together can preserve both parities.':'These choices give the same words, but violate the promise. Try changing one more lab.';
    });
  },
  parity() {
    const f = new Fig('#f-parity',470,374,'Minimum overlap with one GHZ state at a chosen success rate');
    const result = $('#bp-result');
    $('#f-parity').append(result);
    const u = Math.SQRT1_2, x=(Math.sqrt(10)-1)/3, beta=x*(2-x*x)/2;
    const a4=(7/8+2*beta)/(.5+4*beta*(1-u)), other=1+u;
    const overlap=(a,p)=>Math.max(.5,1-2*a*(1-p));
    const pct=(p,k=2)=>(100*p).toFixed(k)+'%';
    on(['bp-success'],()=>{
      const p=val('bp-success')/10000;
      $('#bp-out').textContent=pct(p);
      const zoom=p<=.86, top=zoom ? .525:1, hi=zoom ? .86:1;
      const X=v=>92+334*(v-.85)/(hi-.85), Y=v=>228-177*(v-.5)/(top-.5);
      f.clear();
      f.text(5,21,'Guaranteed GHZ overlap','','start');
      f.text(462,21,zoom?'Near the threshold':'Full scale','s','end');
      for (let i=0;i<=2;i++) {
        const score=.5+(top-.5)*i/2, acc=.85+(hi-.85)*i/2;
        f.line(92,Y(score),426,Y(score),'ax');
        f.text(82,Y(score)+5,pct(score,!zoom||i===0?0:i===1?2:1),'s','end');
        f.text(X(acc),252,pct(acc,i===1?1:0),'s');
      }
      f.text(259,278,'Reader correct');
      f.line(X(p),43,X(p),230,'ax').style.stroke='var(--ink)';
      for(const [slope,line,colour,row,label] of [
        [other,'sig','w',322,'3 labs, or 5 or more'], [a4,'rd','r',357,'4 labs']
      ]){
        const threshold=1-1/(4*slope), y=overlap(slope,p);
        f.poly([[92,228],[X(threshold),228],[426,Y(overlap(slope,hi))]],line);
        f.dot(X(p),Y(y),slope===a4?4.1:6,colour);
        f.line(21,row-5,64,row-5,line);
        f.text(78,row,label,'','start');
        f.text(452,row,pct(y),colour,'end');
      }
      const any=overlap(other,p), four=overlap(a4,p);
      result.textContent=any===.5?'Preparing all zeros already achieves the guarantee for every number of labs.':
        four===.5?'Four labs alone can reach this accuracy with overlap no better than preparing all zeros.':
        p===1?'Perfect answers force a perfect GHZ state at every size.':'This accuracy guarantees overlap above half at every size.';
    });
  },
  majority() {
    const f = new Fig('#f-majority',470,381,'The missing sign, majority vote and remaining products at six laboratories');
    const result=$('#vt-result'), letters=[...'ABCDEF'], ids=letters.map(l=>'vt-'+l);
    $('#f-majority').append(result);
    const sign=g=>g>0?'+':'−';
    function draw(){
      const signs=ids.map(id=>$('#'+id).checked?1:-1), total=signs.reduce((v,g)=>v+g,0);
      f.clear();
      for (const [u,title] of [[30,'Lab'],[142,'Signs received'],[271,'Vote'],[390,'Products kept']]) f.text(u,23,title);
      f.line(5,38,465,38);
      signs.forEach((g,i)=>{
        const y=68+43*i, vote=Math.sign(total-g);
        f.dot(30,y,15,'cell'); f.text(30,y+5,letters[i],'siteletter');
        signs.forEach((a,j)=>{
          const x=77+26*j;
          if(i===j){
            f.box(x,y,19,'shade');
            f.text(x,y+4,'·','s');
          } else f.text(x,y+5,sign(a),a>0?'w':'r');
        });
        f.dot(271,y,15,vote>0?'w':'r'); f.text(271,y+5,sign(vote),'siteletter');
        const kept=signs.filter((a,j)=>i!==j).map(a=>sign(a*vote)).join(' ');
        f.text(390,y+5,kept).classList.add('vt-kept');
      });
      f.line(5,313,465,313);
      f.text(12,346,'Source signs','','start'); f.text(216,346,signs.map(sign).join(' '));
      f.text(460,346,total?'All agree':'Tie','w','end');
      result.textContent=total?'All six votes are '+sign(total)+'. Reversing every sign gives the opposite vote at every lab.':
        'Three signs each way. Each lab votes against its missing sign. These terms give no GHZ overlap.';
    }
    on(ids,draw);
    $('#vt-flip').addEventListener('click',()=>{
      ids.forEach(id=>$('#'+id).checked=!$('#'+id).checked); draw();
    });
  },
  algebraic() {
    const f=new Fig('#f-algebraic',470,384,'The nine possible records and their joint probabilities');
    const result=$('#gt-result');
    $('#f-algebraic').append(result);
    on(['gt-a','gt-b','gt-after'],()=>{
      const a=val('gt-a'), b=val('gt-b'), arrived=$('#gt-after').checked;
      const x=j=>99+99*j, y=i=>56+68*i;
      f.clear();
      f.text(297,23,arrived?'Bob sent '+b:'Bob’s possible labels');
      f.text(70,62,arrived?'Alice sent '+a:'Alice sees '+a);
      for(let j=1;j<=3;j++){
        f.text(x(j),62,String(j),arrived && b===j?'w':'');
        f.text(102,y(j)+6,String(j),a===j?'w':'');
      }
      f.line(133,80,452,80);
      f.line(133,37,133,296);
      for(let i=1;i<=3;i++) for(let j=1;j<=3;j++){
        const active=i===a && (!arrived || b===j), same=i===j;
        if(active) f.add('rect',{x:x(j)-45,y:y(i)-29,width:90,height:58,rx:5,class:'shade'});
        f.text(x(j),y(i),same?'1/6':'1/12',active?'w':'').classList.add('gt-prob');
        f.text(x(j),y(i)+20,same?'Keep':'Correct','s');
      }
      f.line(12,307,454,307);
      f.text(235,342,arrived?'Both labs see the pair':'Chance Alice needs a correction','s');
      f.text(235,372,!arrived?'1/2':a===b?'Keep both qubits as they are':'Correct both qubits','w');
      result.textContent=arrived?
        (a===b?'Equal labels. The operation is complete.':'Different labels. Each lab must undo one sign change.'):
        'From her row alone Alice cannot tell whether the labels agree. The same holds for Bob in his column.';
    });
  },
  switches() {
    const f = new Fig('#f-switches',470,395,'Sources linking three switches to the input, and the two bits decoded at the reader');
    const result=$('#sw-result'), sites=[...'ABC'], settings=['none','AB','AC','BC'];
    $('#f-switches').append(result);
    on(['pairs','joint',...settings,...sites].map(id=>'sw-'+id),()=>{
      const common=$('#sw-joint').checked, active=settings.find(s=>$('#sw-'+s).checked);
      const base=active==='none', data=sites.map(id=>+$('#sw-'+id).checked);
      const choices=[[0,0],[0,1],[1,0],[1,1]];
      const [a,b,c]=data;
      const decoded=base?[1^a^c,b^c]:choices.find(([u,v])=>
        sites.every((s,i)=>!active.includes(s)||[u,v,u^v][i]===data[i]));
      f.clear();
      f.text(8,24,'Input lab sends','','start');
      f.text(461,24,(common?4:5)+' bits','w','end');
      f.line(8,41,461,41);
      f.text(73,82,'Input');
      f.text(319,82,'Basis');
      f.text(434,82,'Bit');
      if(common) f.line(73,198,163,198,'rd');
      sites.forEach((s,i)=>{
        const y=122+76*i, use=base||active.includes(s);
        if(common) f.line(163,198,242,y,'rd');
        else {
          f.line(73,198,163,y,'rd');
          f.line(163,y,242,y,'rd');
          f.box(163,y,16);
        }
        f.dot(242,y,19,active.includes(s)?'w':'cell');
        f.text(242,y+6,s,'siteletter');
        f.text(319,y+6,active.includes(s)?'Z':'X',use?'':'s');
        f.text(434,y+6,data[i],use?'w':'s');
        if(!use) f.line(419,y,449,y,'lg');
      });
      if(common) f.box(163,198,16);
      f.dot(73,198,19,'cell');
      f.text(73,204,'10','siteletter');
      f.text(162,324,common?'One source':'Three pair sources','s');
      f.line(8,343,461,343);
      f.text(8,381,base?'X outcome':'Z outcome','','start');
      f.text(460,381,decoded.join(''),'w','end');
      result.textContent=base?'Start with 10. A flips the first bit, B the second and C both, each when it sends 1.':
        active==='AB'?'A gives the first bit and B the second. Ignore C.':
        active==='AC'?'A gives the first bit. C says whether the bits differ. Ignore B.':
        'B gives the second bit. C says whether the bits differ. Ignore A.';
    });
  },
  widths() {
    const f=new Fig('#f-widths',470,386,'Bits learned from two sums, with the four prescribed coincidences and the fifth pair that must reveal all twelve bits.');
    const result=$('#wd-result');
    $('#f-widths').append(result);
    const planes=[[1,2],[4,8],[5,16],[10,19],[15,24]];
    function mul(a,b,p) {
      let c=0;
      while(b) {
        if(b&1) c^=a;
        b>>=1; a<<=1;
        if(a&(p===11?8:64)) a^=p;
      }
      return c;
    }
    function act(M,v) {
      if(typeof M==='number') return mul(M,v,67);
      const [a,b,c,d]=M,x=v&7,y=v>>3;
      return (mul(a,x,11)^mul(b,y,11))|((mul(c,x,11)^mul(d,y,11))<<3);
    }
    const name=x=>[...'ABCDE'].filter((s,i)=>x&(1<<i)).join('');
    on(['wd-scalar','wd-block'],()=>{
      // Coefficient columns in F_2^12. C=B(A-B)^(-1)(I+A) in each case.
      const [A,B,C]=$('#wd-scalar').checked?[2,5,46]:[[0,1,6,1],[5,1,3,4],[4,3,4,5]];
      const cols=Array.from({length:32},(_,x)=>Array.from({length:6},(_,i)=>{
        const v=1<<i, c=x&16?act(C,v):0;
        return (c^(x&1?v:0)^(x&2?act(A,v):0))|((c^(x&4?v:0)^(x&8?act(B,v):0))<<6);
      }));
      function bits(x,y) {
        const p=[];
        for(let z of [...cols[x],...cols[y]]) while(z) {
          const j=Math.clz32(z);
          if(!p[j]) {p[j]=z;break;}
          z^=p[j];
        }
        return p.filter(Boolean).length;
      }
      let ok=0,total=0;
      for(let x=1;x<32;x++) for(let y=x+1;y<32;y++) if(y<(x^y)) {
        total++;
        const small=planes.slice(0,4).some(([u,v])=>x===u&&y===v);
        if(bits(x,y)===(small?6:12)) ok++;
      }
      f.clear();
      f.text(15,26,'Ask for','s','start');f.text(254,26,'Bits learned','s');f.text(456,26,'Goal','s','end');
      f.line(5,44,465,44);
      planes.forEach(([x,y],i)=>{
        const b=bits(x,y), goal=i===4?12:6, pos=82+i*66;
        f.text(15,pos+6,name(x)+'  /  '+name(y),'','start');
        for(let j=0;j<12;j++) f.box(169+14*j,pos,11,j>=b?'ax':b===goal?'cell':'w');
        f.text(359,pos+6,String(b),b===goal?'':'w');
        f.text(456,pos+6,String(goal),'','end');
        if(i!==4) f.line(5,pos+32,465,pos+32);
      });
      result.textContent=ok+' of '+total+' tests pass. '+(ok===total?'The fifth pair recovers the whole input.':'The last pair still gives just one record’s worth.');
    });
  },
  linking() {
    const f=new Fig('#f-linking',470,404,'Three teamings of a pentagon state, and Bell pairs attained compared with the cut bound.');
    const result=$('#lk-result'), names='HABCD';
    $('#f-linking').append(result);
    // Interleave X,Z label bits. Keep each measured qubit in its eigenstate.
    const pentagon=Array.from(names,(_,i)=>(1<<2*i)|(2<<2*((i+1)%5))|(2<<2*((i+4)%5)));
    function project(rows,op) {
      const flipped=((op&0x55555)<<1)|((op&0xaaaaa)>>1);
      const anti=x=>(x&flipped).toString(2).replaceAll('0','').length%2;
      const b=rows.find(anti);
      return b?rows.map(x=>x===b?op:anti(x)?x^b:x):rows;
    }
    function rank(rows) {
      const pivots=[];
      for(let x of rows) while(x) {
        const k=Math.clz32(x);
        if(!pivots[k]) {pivots[k]=x;break;}
        x^=pivots[k];
      }
      return pivots.filter(Boolean).length;
    }
    on(['lk-x','lk-y','lk-z','lk-double'],()=>{
      const twice=$('#lk-double').checked, max=twice?4:2;
      const op=$('#lk-x').checked?1:$('#lk-y').checked?3:2;
      const rows=twice?project(project([...pentagon,...pentagon.map(x=>x<<10)],1|(2<<10)),2|(3<<10)):project(pentagon,op);
      f.clear();
      f.text(16,24,'State','s','start');f.text(224,24,'Teams','s');
      f.text(450,24,'Bell pairs','s','end');
      f.line(6,39,464,39);
      let missed;
      for(let j=2;j<=4;j++) {
        const y=101+(j-2)*121;
        const ab='A'+names[j], cd=[...names.slice(2)].filter(x=>x!==names[j]).join('');
        const pos=Array.from(names,(_,i)=>[74+46*Math.sin(i*2*Math.PI/5),y-42*Math.cos(i*2*Math.PI/5)]);
        f.poly(pos,'th',true);
        for(const [i,p] of pos.entries()) {
          if(i===0) f.box(...p,29,'tc');
          else f.dot(...p,15,ab.includes(names[i])?'cell':'r');
          f.text(p[0],p[1]+5,names[i],'siteletter');
        }
        f.text(224,y+6,ab+'  |  '+cd);
        const mask=12|(3<<2*j);
        const value=rank(rows.map(x=>x&(twice?mask|(mask<<10):mask)))-max;
        f.text(450,y+6,value+' of '+max,value===max?'':'w','end');
        if(value<max) missed=ab+' against '+cd;
        if(j<4) f.line(6,y+57,464,y+57);
      }
      result.textContent=missed?missed+' loses one Bell pair. Both other splits attain their limit.':
        'Every split attains four pairs. Only one is used in each run.';
    });
  },
  private() {
    const f=new Fig('#f-private',470,392,'Four switch labs. Each label gives the lab and its minimum private rate.');
    const result=$('#pv-result'), sites=[...'ABCD'], extra=['AD','AC','BD'];
    const pos={A:[101,107], B:[369,107], C:[369,269], D:[101,269]};
    $('#f-private').append(result);
    on([...extra,'one','many'].map(k=>'pv-'+k),()=>{
      const edges=['AB','BC','CD',...extra.filter(s=>$('#pv-'+s).checked)];
      const joined=(a,b)=>edges.includes([a,b].sort().join(''));
      const triangles=['ABC','ABD','ACD','BCD'].filter(([a,b,c])=>
        joined(a,b)&&joined(b,c)&&joined(a,c));
      const pay=s=>triangles.some(t=>t.includes(s));
      const more=sites.filter(pay).length, one=$('#pv-one').checked;
      f.clear();
      f.text(235,25,'Bits sent per input qubit');
      f.line(8,43,462,43);
      for(const [a,b] of edges) {
        const inTri=triangles.some(t=>t.includes(a)&&t.includes(b));
        f.line(...pos[a],...pos[b],inTri?'sig':'rd').classList.add('pv-edge');
      }
      for(const s of sites) {
        const [x,y]=pos[s];
        f.dot(x,y,36,pay(s)?'w':'cell');
        f.text(x,y+6,s+'  '+(pay(s)?'1½':'1'),'siteletter');
      }
      f.line(8,325,462,325);
      f.text(10,354,'Input lab','','start');
      f.text(460,354,one?'2 bits':'3 bits','w','end');
      f.text(10,383,'All five labs','','start');
      f.text(460,383,((one?6:7)+more/2)+' bits','','end');
      result.textContent=more===4?'Every switch belongs to a triangle. Each pays the extra half bit.':
        more===3?'Only '+triangles[0]+' forms a triangle. '+sites.find(s=>!pay(s))+' sends just one bit per qubit.':
        'No triangle. All four switches attain the one-bit minimum.';
    });
  },
  precision() {
    const f=new Fig('#f-precision',470,386,'Chances of individual indices and the error bound for one joint rotation');
    const result=$('#pc-result'), slider=$('#pc-index');
    $('#f-precision').append(result);
    on(['pc-index','pc-infinite'],()=>{
      const infinite=$('#pc-infinite').checked;
      const L=infinite?Infinity:val('pc-index');
      slider.disabled=infinite;
      $('#pc-value').value=infinite?'∞':L;
      f.clear();
      f.text(12,24,'Index','s','start'); f.text(456,24,'Probability','s','end');
      f.line(12,38,456,38);
      const count=Math.min(6,L);
      for(let k=1;k<=count;k++){
        const y=66+(k-1)*37;
        const more=k===count && k<L;
        const den=2**(k-(k===count?1:0));
        f.text(12,y+5,more?k+' or more':String(k),k===L?'w':'','start');
        f.add('rect',{x:108,y:y-9,width:504/den,height:18,rx:3,class:(k===L?'w':'cell')+' pc-bar'});
        f.text(456,y+5,'1/'+den,k===L?'w':'','end');
      }
      f.line(12,282,456,282);
      f.text(12,314,'Labels per lab','','start');
      f.text(456,314,infinite?'Countably many':String(25*L),'','end');
      f.text(12,358,'Error at most','','start');
      f.text(456,358,infinite?'0':'1/'+(25*2**(L-2)),'w','end');
      result.textContent=infinite?'Exact rotation. There is no last index, and the average index is two.':
        'A share of '+Math.ceil(Math.log2(25*L))+' qubits suffices in each lab. The average index is '+(2-2**(1-L)).toFixed(5)+'.';
    });
  },
  seven() {
    const f = new Fig('#f-seven',470,391,'The five selected sites and the four maximum numbers of classical messages');
    const result = $('#sv-result'), slider = $('#sv-index'), labs = [...'ABCDEFG'];
    $('#f-seven').append(result);
    const any = labs.flatMap((a,i)=>labs.slice(i+1).map(b=>a+b));
    const arcs = labs.map((a,i)=>a+labs[(i+1)%7]);
    const coord = (i,r=103) => [235+r*Math.sin(i*2*Math.PI/7),125-r*Math.cos(i*2*Math.PI/7)];
    on(['sv-any','sv-arc','sv-index'],()=>{
      const arc = $('#sv-arc').checked, groups = arc?arcs:any;
      slider.max = groups.length;
      const skip = groups[val('sv-index')-1];
      const picked = labs.filter(x=>!skip.includes(x));
      f.clear();
      f.dot(235,125,103,'ax');
      labs.forEach((x,i)=>{
        const [u,v] = coord(i), heard = picked.includes(x);
        if (heard) f.line(...coord(i,84),...coord(i,32),'sig','sig');
        f.dot(u,v,17,heard?'w':'th');
        f.text(u,v+5,x,heard?'siteletter':'');
      });
      f.text(235,130,'Read');
      f.text(235,260,'Group '+slider.value+' of '+groups.length+'     ·     '+picked.join(' '),'w');
      f.line(8,278,462,278); f.line(8,315,462,315);
      f.text(13,303,'Maximum messages','','start');
      f.text(306,303,'Bits'); f.text(415,303,'Qubits');
      const entries = arc ? [4,16,4,16] : [3,16,2,8];
      ['Same possibilities','Same probabilities'].forEach((s,i)=>{
        const y=342+34*i;
        f.text(13,y,s,'','start');
        f.text(306,y,entries[2*i],'w'); f.text(415,y,entries[2*i+1],'r');
      });
      result.textContent = 'Labs '+skip.split('').join(' and ')+' sit out this test. '+(arc
        ? 'All seven groups are consecutive, including across the join.'
        : 'The other twenty groups must obey the same rule.');
    });
  },
  threshold() {
    const f = new Fig('#f-threshold',470,384,'Positive rate below a line rising from half to three quarters');
    const result = $('#th-result');
    $('#f-threshold').append(result);
    on(['th-qubits','th-test'],()=>{
      const q=val('th-qubits'), v=val('th-test'), b=50+q/4;
      const x = t=>67+3.7*t, y = t=>312-2.35*t;
      f.clear();
      f.text(10,20,'Visible share of the labs','','start');
      f.text(455,20,v+'%','w','end');
      f.text(10,46,'Boundary for '+q+'% qubits','','start');
      f.text(455,46,b+'%','r','end');
      f.poly([[x(0),y(0)],[x(100),y(0)],[x(100),y(75)],[x(0),y(50)]],'shade',true);
      for (let p=0;p<=100;p+=25) {
        f.line(x(0),y(p),x(100),y(p));
        f.line(x(p),y(0),x(p),y(100));
        f.text(x(0)-10,y(p)+5,p+'%','s','end');
        f.text(x(p),y(0)+25,p+'%','s');
      }
      f.line(x(0),y(50),x(100),y(75),'rd');
      f.text(x(q<44?68:25),y(Math.abs(v-85)<6?74:85)+5,'Rate zero','halo');
      f.text(x(q<50?72:30),y(Math.abs(v-35)<6?16:35)+5,'Positive rate','halo');
      f.line(x(q),y(0),x(q),y(v),'sig');
      f.line(x(0),y(v),x(q),y(v),'sig');
      f.dot(x(q),y(b),6,'r'); f.dot(x(q),y(v),9,'w');
      f.text(x(50),373,'Share of qubits');
      result.textContent = v<b?'Positive rate. The visible share is below '+b+'%.':
        v===b?'Rate zero, even when approaching this point from below.':'Rate zero. The number of messages stays bounded.';
    });
  },
  erasures() {
    const f = new Fig('#f-erasures',470,383,'Two alternative missing arcs and the sites outside both arcs');
    const result = $('#er-result');
    $('#f-erasures').append(result);
    on(['er-n','er-b','er-first','er-three'],()=>{
      const n=val('er-n'), D=$('#er-three').checked?3:2;
      $('#er-b').max=Math.floor(n/2); $('#er-first').max=n;
      const b=val('er-b'), start=val('er-first')-1, k=n-2*b;
      const exceptional=D===2 && b===1 && n%2;
      const coord=i=>[235+129*Math.sin(i*2*Math.PI/n),152-129*Math.cos(i*2*Math.PI/n)];
      f.clear();
      for (let i=0;i<n;i++) {
        const j=(i-start+n)%n, [u,v]=coord(i);
        f.line(u,v,...coord(i+1),'ax');
        if (j<b-1 || (j>=b && j<2*b-1)) f.line(u,v,...coord(i+1),j<b?'sig':'rd');
      }
      for (let i=0;i<n;i++) {
        const j=(i-start+n)%n, [u,v]=coord(i);
        f.dot(u,v,18,j<b?'w':j<2*b?'r':'cell');
        f.text(u,v+5,i+1,'siteletter');
      }
      f.text(235,117,n+' sites');
      f.text(235,150,'Lose '+b+' at a time');
      f.text(235,185,n+' − 2 × '+b+' = '+k,'w');
      ['First loss','Alternative','Outside both'].forEach((s,i)=>{
        f.dot(14+i*151,322,6,['w','r','cell'][i]);
        f.text(27+i*151,327,s,'','start');
      });
      f.line(8,344,462,344);
      f.text(235,372,exceptional?'Dimension '+D**k+' is impossible':'Maximum dimension   '+D+[...String(k)].map(x=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[x]).join('')+' = '+(D**k).toLocaleString('en'),'r');
      result.textContent = exceptional?'One lost qubit with odd length. The entropy bound is strict.':
        'One code stores '+k+' '+(D===2?'qubit':'three-level system')+(k===1?'':'s')+' and corrects every arc of length '+b+'.';
    });
  },
  marginals() {
    pairExperiment('marginals','mg',(f,result,pairs,labs)=>{
      f.line(8,301,462,301);
      f.text(235,331,pairs.length+' uniform pair'+(pairs.length===1?'':'s')+' out of ten','w');
      f.text(235,364,'All five singles   ·   No triples');
      result.textContent = 'A line joins exactly the pairs that look uniform together. '+(pairs.length===10?'Here every pair does.':(10-pairs.length)+' of the ten pairs must fail the test.');
      return [];
    });
  },
  matroid() {
    pairExperiment('matroid','mt',(f,result,pairs,labs)=>{
      const common=labs.filter(x=>pairs.every(p=>p.includes(x)));
      const disjoint=pairs.some(p=>pairs.some(q=>![...p].some(x=>q.includes(x))));
      const [why,rate] = !pairs.length ? ['Single losses only','3'] :
        disjoint ? ['Two disjoint pairs','1'] :
        common.length ? ['A site in every pair','2'] : ['Three sides of a triangle','5/3'];
      f.line(8,301,462,301);
      f.text(235,331,why);
      f.text(235,364,'Maximum rate   '+rate,'w');
      result.textContent = pairs.length+(pairs.length===1?' required pair loss. ':' required pair losses. ')+(rate==='5/3'?'With suitable blocks, store five qubits of data per three qubits at each site.':
        'At the maximum the whole code stores '+rate+' × m qubits.');
      return pairs.length?common:[];
    });
  },
  circleorders() {
    const f = new Fig('#f-circleorders', 476, 407, 'Three flashes, three listeners and a clockwise list of the six events.');
    const result = $('#co-result'), edges = ['AU','BU','BV','CV','CW','AW'];
    $('#f-circleorders').append(result);
    const related = (x,y) => x === y || edges.includes(x+y) || edges.includes(y+x);
    const triples = edges.flatMap(([x,y]) => [...'ABCUVW'].filter(z => !related(x,z) && !related(y,z)).map(z => [x,y,z]));
    on(['co-triple','co-swap'], () => {
      const list = $('#co-swap').checked ? 'AWBCUV' : 'AWBUCV';
      const dist = (x,y) => (list.indexOf(y) - list.indexOf(x) + 6) % 6;
      const passes = ([x,y,z]) => dist(x,y) < dist(x,z);
      const current = triples[val('co-triple')-1], [a,b,c] = current;
      const point = x => [88+150*('ABCUVW'.indexOf(x)%3), 'ABC'.includes(x) ? 125 : 35];
      const clock = (i,r=96) => [238+r*Math.sin(i*Math.PI/3),268-r*Math.cos(i*Math.PI/3)];
      const label = (x,[u,v]) => {
        const color = x === c ? 'r' : [a,b].includes(x) ? 'w' : '';
        f.dot(u,v,16,'shade');
        f.text(u,v+5,x,color);
      };
      f.clear();
      for (const [x,y] of edges) {
        const [u,v] = point(x), [r,s] = point(y), highlighted = a === x && b === y;
        const t = 18/Math.hypot(r-u,s-v);
        f.line(u+(r-u)*t,v+(s-v)*t,r-(r-u)*t,s-(s-v)*t,highlighted?'sig':'ax',highlighted?'sig':'ink');
      }
      for (const x of list) label(x,point(x));
      f.line(22,153,454,153);
      for (let i=0; i<6; i++) {
        const active = dist(a,list[i]) < dist(a,b);
        f.poly(Array.from({length:19}, (_,j) => clock(i+.20+j/30)),active?'sig':'ax')
          .setAttribute('marker-end','url(#f-circleorders-'+(active?'sig':'ink')+')');
        label(list[i],clock(i));
      }
      f.text(238,262, 'Start at '+a);
      f.text(238,290, passes(current) ? b+' before '+c : c+' before '+b, passes(current)?'w':'r');
      const count = triples.filter(passes).length;
      result.textContent = a+' → '+b+' with '+c+' unrelated to both. '+(passes(current)?'This triple passes. ':'This triple fails. ')+count+' of '+triples.length+' pass with this list.';
    });
  },

  threechains() {
    const f = new Fig('#f-threechains', 480, 407, 'Three parts travel clockwise while the flashes travel in both directions.');
    const result = $('#tc-result');
    $('#f-threechains').append(result);
    const clock = (u,r=135) => [240+r*Math.sin(u*Math.PI/3),198-r*Math.cos(u*Math.PI/3)];
    const angle = (x,y) => Math.min(Math.abs(x-y),6-Math.abs(x-y));
    on(['tc-time'], () => {
      const t = val('tc-time'), parts = [0,2,4], moved = t/2;
      f.clear();
      f.dot(240,198,135,'ax');
      parts.forEach((p,i) => {
        f.dot(...clock(p),5,'r');
        f.text(...clock(p,162),'ABC'[i],'r');
        f.poly(Array.from({length:61}, (_,j) => clock(p+moved*j/60)), 'th');
        if (t>0) for (const sign of [-1,1]) {
          const r = 104+10*i;
          f.poly(Array.from({length:61}, (_,j) => clock(p+sign*t*j/60,r)), 'sig').setAttribute('marker-end','url(#f-threechains-sig)');
        }
        f.dot(...clock(p+moved),8,'tc');
        if (t === 2) f.text(...clock(p+moved,162),'UVW'[i]);
      });
      f.text(240,186,'Time '+fmt(t,2));
      f.text(240,215,'Speed ½','s');
      f.line(70,389,103,389,'th'); f.text(114,394,'Parts','','start');
      f.line(238,389,271,389,'sig','sig'); f.text(283,394,'Flashes','w','start');
      const heard = parts.map(p => parts.map((q,i) => angle(p+moved,q)<=t+1e-12?'ABC'[i]:'').join(''));
      result.textContent = 'Flashes received by each part in turn, starting with the one that sent A. '+heard.join('  ·  ')+'.'+(t===2?' Each pair occurs once.':'');
    });
  },

  replies() {
    const f = new Fig('#f-replies', 480, 414, 'Time runs upward. A and B can wait for two replies from the same third cell.');
    const result = $('#rp-result'), X = x => 82 + 79*x, T = t => 363 - t*53;
    $('#f-replies').append(result);
    on(['rp-z','rp-side'], () => {
      const extra = $('#rp-z').checked, z = $('#rp-side').checked?2.5:1.5;
      const sites = {A:0, B:4, x:0, y:4, z};
      const delay = (a,b) => Math.abs(sites[a]-sites[b]);
      $('#rp-extra').style.opacity = extra ? 1 : .32;
      $('#rp-extra').style.textDecoration = extra ? '' : 'line-through';
      $('#rp-side').disabled = !extra;
      const ops = [op('A',0,'W','x',1),op('B',0,'W','y',1)];
      if (extra) for (const th of 'AB') ops.push(op(th,.4,'W','z',1));
      for (const th of 'AB') ops.push(op(th,.6+(extra?2*delay(th,'z'):0),'R',th==='A'?'y':'x'));
      const reads = simulate(ops,delay).slice(-2);
      f.clear();
      f.line(24,T(0),24,T(6.1),'ax','ink'); f.text(24,27,'time','s');
      for (let i=0;i<=6;i++) {
        f.text(15,T(i)+5,i,'s','end');
        f.line(24,T(i),X(4),T(i));
      }
      if (extra) {
        f.line(X(z),T(0),X(z),T(6),'ax');
        f.text(X(z),T(6)-14,'z');
      }
      ['A','B'].forEach((th,i) => {
        const x = X(sites[th]), side = i ? 1 : -1;
        f.line(x,T(0),x,T(6),'th');
        f.text(x,T(6)-14,th+' at '+'xy'[i]);
        f.line(x,T(0),X(4-sites[th]),T(4),'rd','rd');
        f.dot(x,T(0),5,'tc');
        f.text(x,T(0)+27,'xy'[i]+' ← 1','m');
        if (extra) {
          const arrive = .4+delay(th,'z');
          f.line(x,T(.4),X(z),T(arrive),'sig','sig');
          f.line(X(z),T(arrive),x,T(2*arrive-.4),'sig','sig');
          f.dot(X(z),T(arrive),4,'w');
          f.text(X(z)+(arrive<2?-1:1)*(z<2?-1:1)*16,T(arrive)+5,arrive<2?'1st':'2nd','s halo',((arrive<2)===(z<2))?'start':'end');
        }
        const t = ops.at(-2+i).t;
        f.dot(x,T(t),6,'tc');
        f.text(x+side*13,T(t)+5,'yx'[i]+' → '+reads[i],'m halo',i?'start':'end');
      });
      result.textContent = 'Dashed lines show when news of x and y arrives. '+(extra?'The solid paths to z and back make '+(z<2?'B':'A')+' read 1.':'Both reads finish before news arrives.');
    });
  },

  knowledge() {
    const f = new Fig('#f-knowledge', 470, 394, 'Arrival times and the possible plays in Bob’s view');
    const result = $('#kn-result'), X = t => 51 + t * 21;
    $('#f-knowledge').append(result);
    on(['kn-time', 'kn-copy'], () => {
      const t = val('kn-time'), copy = $('#kn-copy').checked;
      f.clear();
      f.text(15, 21, 'Alice writes  →  cell  →  Bob', '', 'start');
      f.text(450, 21, 'time ' + t, 'w', 'end');
      f.add('rect', {x: X(0), y: 40, width: X(t)-X(0), height: 125, rx: 5, class: 'shade'});
      f.line(X(t), 38, X(t), 168, 'sig');
      [[0,8,17],[4,6,9]].forEach(([start,cell,end], i) => {
        const y = 74 + 62*i;
        f.text(17, y+5, i ? 'y' : 'x', 'm');
        f.line(X(start), y, X(end), y, 'ax');
        f.line(X(start), y, X(Math.min(t,end)), y, 'sig');
        f.dot(X(start), y, 5); f.box(X(cell), y, 11); f.dot(X(end), y, 6, t >= end ? 'w' : 'tc');
        for (const v of [start,cell,end]) f.text(X(v), y-13, v, 'm halo');
        f.text(449, y+5, t >= end ? '1' : '?', 'm');
      });
      f.text(39, 201, 'x', 'm'); f.text(99, 201, 'y', 'm'); f.text(147, 201, 'At Bob’s decision', 's', 'start');
      let count = 0;
      for (let i = 0; i < 4; i++) {
        const x = i >> 1, y = i & 1, y0 = 238 + i*42;
        const allowed = !copy || x === y, possible = allowed && (t < 9 || y) && (t < 17 || x);
        const why = !allowed ? 'excluded by the rule' : !possible ? 'ruled out by a reply' :
          i === 3 ? 'possible  ·  actual play' : 'possible';
        if (possible) { count++; f.add('rect', {x:10, y:y0-21, width:442, height:34, rx:6, class:'shade'}); }
        f.text(39, y0, x, possible ? 'm' : 's'); f.text(99, y0, y, possible ? 'm' : 's');
        f.text(147, y0, why, possible ? 'w' : 's', 'start');
      }
      result.textContent = count === 1 ? (t < 17 ? 'The copy rule lets Bob infer x from y. The reply for x is still on its way.' :
        'Both replies have arrived. Only the actual play remains possible.') :
        count + ' plays remain possible. Bob ' + (t < 9 ? 'knows neither value.' : 'knows y. Either value of x still fits.');
    });
  },

  sharing() {
    const f = new Fig('#f-sharing', 470, 394, 'The three records and what the two outer records imply together');
    const result = $('#sh-result'), X = x => 235 + 54*x;
    $('#f-sharing').append(result);
    on(['sh-time'], () => {
      const t = val('sh-time'), sites = [-1.5,2], labs = [-3,1,3];
      f.clear();
      f.text(15, 21, 'This play has r = 0 and z = 1', '', 'start'); f.text(450, 21, 'time ' + t, 'w', 'end');
      f.line(17, 82, 453, 82);
      [-3,-1.5,0,1,2,3].forEach(x => {
        if (sites.includes(x)) f.box(X(x),82,14); else f.dot(X(x),82,6);
        f.text(X(x), 110, x === -1.5 ? '−1½' : x === -3 ? '−3' : x, 'm');
        f.text(X(x), 61, ['Left','r','sender','Middle','sum','Right'][[-3,-1.5,0,1,2,3].indexOf(x)], 's');
      });
      f.text(15, 159, 'Record', 's', 'start'); f.text(206,159,'r','s'); f.text(274,159,'sum','s'); f.text(391,159,'possible z','s');
      const arrivals = labs.map(x => sites.map(m => Math.abs(m) + Math.abs(m-x)));
      arrivals.push(sites.map((_,j) => Math.min(arrivals[0][j],arrivals[2][j])));
      const knows = arrivals.map(a => a.every(v => t >= v));
      arrivals.forEach((a,i) => {
        const y = 199+i*44;
        if (knows[i]) f.add('rect', {x:8, y:y-23, width:450, height:35, rx:6, class:'shade'});
        f.text(17, y, ['Left','Middle','Right','Left + Right'][i], '', 'start');
        a.forEach((v,j) => f.text(206+j*68, y, t >= v ? j : '·', t >= v ? 'm' : 's'));
        f.text(391, y, knows[i] ? '1' : '0 or 1', knows[i] ? 'w' : 's');
      });
      f.line(12, 365, 458, 365);
      f.text(235,388,knows.slice(0,3).every(Boolean) ? 'The value is common knowledge.' : 'The value is still not common knowledge.', 's');
      result.textContent = t < 3 ? 'No replies have arrived yet.' : t < 4 ? 'Nobody knows z alone. The two outside records already determine it.' :
        t < 6 ? 'Middle knows z. Left and Right each consider both values possible.' :
        t < 7 ? 'Right now has both replies. Left is still missing the sum.' : 'All three know z and know that the others do too.';
    });
  },

  together() {
    const f = new Fig('#f-together', 470, 410, 'Readers above a sender and the disjoint windows for launch times');
    const result = $('#po-result');
    $('#f-together').append(result);
    on(['po-n'], () => {
      const n = val('po-n'), e = 1/(16*n), X = t => 56+182*t;
      const row = i => 345-134*(i-1)/(n-1);
      f.clear();
      f.line(92, 145, 338, 145);
      f.line(215, 145, 215, 22, 'sig');
      for (const x of [92, 338]) {
        f.line(215, 22, x, 145, 'rd');
        f.dot(x, 145, 6, 'r');
        f.text(x, 169, 'by time 3', 'r');
      }
      f.box(215,145,12); f.text(215,169,'sender');
      f.text(25,31, 'Height 1', 's', 'start');
      f.text(452,31, n + ' to learn the bit', 'w','end');
      for (let i=1; i<=n; ++i) {
        const y = i/n, last = 3-Math.hypot(1,y)+e-y;
        f.dot(215,145-123*y,4.7,'w');
        f.text(231,150-123*y,i,'halo','start');
        f.text(35,row(i)+4,i,'s','end');
        f.line(X(0),row(i),X(2.12),row(i));
        f.line(X(Math.max(0,last-11*e)),row(i),X(last),row(i),'sig').setAttribute('style','stroke-width:7');
        f.dot(X(last),row(i),4.6);
      }
      f.line(X(0),362,X(2.15),362,'ax','ink');
      for (const t of [0,.5,1,1.5,2]) {
        f.line(X(t),358,X(t),367,'th'); f.text(X(t),384,t,'m');
      }
      f.text(242,405,'Launch time   ·   dot at the last possible date','s');
      result.textContent = n + ' readers learn the same bit. Exactly ' + n + ' launch dates and ' + n + ' transmitted bits are needed.';
    });
  },

  bitdates() {
    const f = new Fig('#f-bitdates',470,397,'Reachable readers on each launch date and the minimum bit count');
    const result = $('#bd-result');
    $('#f-bitdates').append(result);
    on(['bd-d'], () => {
      const d = val('bd-d'), X = i => 52+54*i, Y = i => 68+38*i;
      f.clear();
      f.text(36,28,'Time','s');
      for (let i=1; i<=7; ++i) f.text(X(i),28,i,'m');
      f.line(10,42,458,42);
      for (let l=0; l<6; ++l) {
        const last = 7-l, active = l<d;
        f.text(36,Y(l)+5,l ? 2+l : 0,active?'m':'s');
        f.line(X(1),Y(l),X(last),Y(l));
        for (let i=1; i<=last; ++i) {
          const end = i === 1 || i === last;
          if (!active) f.add('circle',{cx:X(i),cy:Y(l),r:4,class:'ax'});
          else f.dot(X(i),Y(l),end?8:4,end?'w':'tc');
        }
      }
      f.line(10,284,458,284);
      f.text(36,316,'Bits','s');
      for (let i=1; i<=7; ++i) {
        const single = i === 1 || i > 7-d;
        f.text(X(i),316,single?1:2,single?'w':'');
      }
      f.dot(30,356,7,'w'); f.text(47,361,'Can receive a private reply','s','start');
      f.add('circle',{cx:30,cy:382,r:4,class:'ax'}); f.text(47,387,'Date left out of this schedule','s','start');
      result.textContent = d + (d===1?' date gives ':' dates give ') + (d+1) + ' readers a private channel. The minimum is ' + (13-d) + ' bits.';
    });
  },

  slots() {
    const f = new Fig('#f-slots',470,391,'Readers hearing each site and smallest audience available in each row');
    const result = $('#sl-result');
    $('#f-slots').append(result);
    on(['sl-s','sl-i'], () => {
      const s = val('sl-s'), reader = val('sl-i'), groups = s-7;
      const menu = [], X = j => 72+324*j/(s-1), Y = i => 83+31*(i-1);
      const add = (last,skip) => menu.push(Array.from({length:last},(_,j)=>j+1).filter(i=>i!==skip));
      for (let j=1; j<=7; j++) add(8,j);
      if (groups===1) add(7,0);
      else {
        let p = -1;
        for (let k=0; k<groups; k++) {
          p += Math.floor(8/groups) + (k<8%groups ? 1 : 0);
          add(k===0?p+1:p,k===0?1:2);
        }
      }
      const best = i => menu.filter(a=>a.includes(i)).reduce((a,b)=>a.length<=b.length?a:b);
      const chosen = best(reader), col = menu.indexOf(chosen);
      f.clear();
      f.text(14,23,'Reader','','start');
      f.text(234,23,s+' sites','');
      f.text(444,23,'Bits');
      f.line(8,39,462,39); f.line(8,323,462,323);
      f.add('rect',{x:8,y:Y(reader)-13,width:454,height:26,rx:6,class:'shade'});
      f.add('rect',{x:X(col)-10.5,y:46,width:21,height:269,rx:6,class:'sig'});
      let sum=0;
      for (let i=1; i<=8; i++) {
        const count=best(i).length;
        sum+=count;
        f.text(29,Y(i)+5,i,i===reader?'w':'m');
        f.text(444,Y(i)+5,count,i===reader?'w':'m');
      }
      menu.forEach((a,j)=>{
        f.text(X(j),62,a.length,j===col?'w':'s');
        a.forEach(i=>f.dot(X(j),Y(i),j===col?5.6:4.2,j===col?'w':'tc'));
      });
      f.text(14,350,'Fewest listeners at a site reaching reader '+reader,'s','start');
      f.text(444,350,chosen.length,'w');
      f.text(14,380,'Minimum total','','start');
      f.text(456,380,sum+' bits','w','end');
      result.textContent = 'Reader '+reader+' hears the marked site. '+(chosen.length===1?'It is the only listener.':'Its listeners are '+chosen.join(', ')+'.')+' The top row counts listeners per site.';
    });
  },

  ballcount() {
    const f = new Fig('#f-ballcount',470,372,'Sharp radius of a sphere cover with a given number of balls');
    const result = $('#bc-result');
    $('#f-ballcount').append(result);
    on(['bc-k'], () => {
      f.clear();
      const k = val('bc-k'), r = Math.floor(k/2), X = m => 36+22.6*m, Y = s => 313-243*(s-1);
      const radius = m => Math.min(2, Math.max(2*k/m,1+r/m));
      f.text(14,26,'Smallest radius','','start');
      f.text(451,26,'k = ' + k,'w','end');
      for (const level of [1,1.25,1.5,1.75,2]) {
        f.line(X(.6),Y(level),X(18.6),Y(level));
        f.text(41,Y(level)+4,level,'s','end');
      }
      for (let m=1; m<=18; ++m) {
        if (m===1 || m%3===0) f.text(X(m),333,m,'m');
        const x = X(m), y = Y(radius(m));
        if (m === k) { f.line(x,49,x,60,'sig'); f.text(x,43,'k','w'); }
        f.dot(x,y,m===k?7:5,m<=k?'w':'tc');
      }
      f.text(240,364,'Number of balls','s');
      result.textContent = 'With ' + k + ' balls the radius must be 2. With ' + (k+1) + ' balls it can fall to ' + fmt(radius(k+1),3) + ' (rounded).';
    });
  },

  normbits() {
    const f = new Fig('#f-normbits',470,397,'Worst number of bits for the circle and for a polygon with opposite sides');
    const result = $('#nb-result');
    $('#f-normbits').append(result);
    on(['nb-k'], () => {
      f.clear();
      const k=val('nb-k'), X=n=>31+22.8*n, Y=b=>339-b*1.36;
      const point=i=>{
        const a=Math.PI*(i+.5)/k;
        return [81+53*Math.cos(a),71-53*Math.sin(a)];
      };
      for (let j=0; j<2*k; j++) {
        f.line(...point(j),...point(j+1),j%2?'th':'sig');
        if (j%2===0) f.dot(...point(j),4.6,'w');
      }
      f.text(155,33,2*k+' sides','w','start');
      f.text(155,61,k+' marked vertices meet all sides.','s','start');
      f.text(155,88,'The '+k+' coloured sides are disjoint.','s','start');
      f.line(9,135,459,135);
      f.text(10,157,'Bits','','start');
      f.dot(135,152,4,'tc'); f.text(150,157,'Circle','s','start');
      f.box(262,152,9,'w'); f.text(277,157,'Polygon','s','start');
      for (const b of [0,40,80,120]) {
        f.line(X(1)-5,Y(b),X(16)+6,Y(b)); f.text(39,Y(b)+4,b,'s','end');
      }
      let cost=1;
      for(let n=1; n<=16; ++n){
        cost+=Math.min(n-1,k);
        const c=1+n*(n-1)/2;
        if (n===1||n%2===0) f.text(X(n),360,n,'m');
        f.dot(X(n),Y(c),5.4,'tc');
        f.box(X(n),Y(cost),7,'w');
      }
      f.text(430,Y(121)+5,121,'','start');
      f.text(430,Y(cost)+5,cost,'w','start');
      f.text(234,388,'Number of readers','s');
      result.textContent = 'With 16 readers the worst minimum is '+cost+' bits for the '+(2*k)+'-sided polygon and 121 bits for the circle.';
    });
  },

  levels() {
    const f = new Fig('#f-levels', 470, 400, 'Allowed pairs, distance from the actual play and knowledge in each order');
    const result = $('#lv-result');
    $('#f-levels').append(result);
    on(['lv-path','lv-all','lv-copy','lv-wide','lv-first','lv-step'], () => {
      const n = $('#lv-wide').checked ? 4 : 2, d = val('lv-step'), pairs = [];
      const ordered = $('#lv-first').checked;
      for (let x=0; x<n; x++) for (let y=0; y<n; y++) {
        if ($('#lv-all').checked || x === y || ($('#lv-path').checked && x === y+1))
          pairs.push({x, y, steps:Infinity, p:x < n-1 || y < n-1});
      }
      const start = pairs[0], last = pairs.at(-1);
      start.steps = 0;
      // With a prescribed order, one step can stay put even when the next
      // one will reach a new pair. Stop after both readers add nothing.
      for (let k=1, idle=0; idle<2; k++) {
        const reachable = (t,u) => ordered ? (k%2 ? t.x === u.x : t.y === u.y) :
          (t.x === u.x || t.y === u.y);
        const more = pairs.filter(t => t.steps === Infinity && pairs.some(u => u.steps < k && reachable(t,u)));
        more.forEach(t => t.steps = k);
        idle = more.length ? 0 : idle+1;
      }
      const knows = (key, claim) => t => pairs.every(u => t[key] !== u[key] || claim(u));
      const alice = knows('x', t => t.p), bob = knows('y', t => t.p);
      const test = pairs.filter(t => t.steps <= d), ok = test.every(t => t.p);
      const common = pairs.every(t => t.steps === Infinity || t.p);
      f.clear();
      const pitch = 208 / n, X = i => 49 + (i+.5)*pitch, Y = i => 58 + (i+.5)*pitch;
      f.text(153,19,'Alice'); f.text(18,44,'Bob','s');
      for (let i=0; i<n; i++) { f.text(X(i),44,i,'m'); f.text(18,Y(i)+5,i,'m'); }
      for (const t of pairs) {
        const x = X(t.x), y = Y(t.y), active = t.steps <= d;
        const stroke = !t.p ? 'sig' : t === start ? 'rd' : 'line';
        const fill = active ? (t.p ? 'yes' : 'shade') : 'panel';
        f.add('rect', {x:x-pitch/2+3, y:y-pitch/2+3, width:pitch-6, height:pitch-6, rx:6,
          style:'stroke:var(--'+stroke+');stroke-width:'+(stroke==='line'?1:2.5)+';fill:var(--'+fill+')'});
        f.text(x,y+6, t.steps === Infinity ? '–' : t.steps, !t.p ? 'w' : t === start ? 'r' : 'm');
      }
      f.text(285,43,'Start at (0, 0)','r','start');
      f.text(285,71,'P fails at ('+(n-1)+', '+(n-1)+')','w','start');
      f.text(285,114,ordered ? 'Alice first' : 'Either order','','start');
      f.text(285,138,'Squares show the','s','start');
      f.text(285,157,'fewest steps.','s','start');
      f.text(285,193,'Within '+d+(d===1?' step':' steps'),'','start');
      f.text(285,218,test.length+' of '+pairs.length+' pairs','s','start');
      f.text(285,247,ok ? 'P holds throughout' : 'P fails here',ok ? 'r' : 'w','start');
      const rows = [['Both know P',alice(start) && bob(start)],['Alice knows that Bob knows P',knows('x',bob)(start)],
        ['Bob knows that Alice knows P',knows('y',alice)(start)],['P is common knowledge',common]];
      f.line(14,279,454,279);
      rows.forEach(([label,value],i) => {
        f.text(16,303+29*i,label,'','start');
        f.text(451,303+29*i,value ? 'yes' : 'no',value ? 'r' : 'w','end');
      });
      result.textContent = common ? 'Each equal pair stands alone. The pair where P fails is unreachable from (0, 0).' :
        'The first failure is at level '+last.steps+'. '+(ok ? 'Increase the number of steps to reach it.' : 'The highlighted pairs now include the one where P fails.');
    });
  },

  apart() { // the nine writes: threads and cells on a line, and in the arrangement that works in the plane
    const [a, b] = document.querySelectorAll('#apart .pane'), draw = (f, P, C, dy) => {
      P.forEach(([x, y], i) => { f.dot(x, y, 9); f.text(x + (dy[i][0] || 0), y + dy[i][1], i + 1); });
      C.forEach(([x, y], i) => { f.box(x, y, 34); f.text(x, y + 6, 'xyz'[i], 'm').setAttribute('style', 'fill:var(--bg)'); }); };
    const f = new Fig(a, 340, 230, 'Three threads and three cells on a line'), g = new Fig(b, 341, 230, 'Three threads at the corners of a triangle, and each cell in the middle of the side opposite its own thread');
    f.line(10, 125, 330, 125, 'ax'); draw(f, [[30, 125], [170, 125], [310, 125]], [[240, 125], [76, 125], [124, 125]], [[0, -20], [0, -20], [0, -20]]);
    const P = [[170, 36], [52, 200], [288, 200]], mid = (p, q) => [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2]; g.poly(P, 'ax', true);
    draw(g, P, [mid(P[1], P[2]), mid(P[0], P[2]), mid(P[0], P[1])], [[0, -16], [-22, 6], [22, 6]]);
  },

  start() {
    const f = new Fig('#f-start', 560, 450, 'Two threads and two memory cells at different places, with news travelling between them');
    for (const r of [45, 90, 135]) f.add('circle', {cx: 150, cy: 300, r, class: 'ax'});
    f.line(150, 300, 246, 126, 'sig', 'sig'); f.line(265, 121, 428, 320, 'rd', 'rd'); f.line(440, 335, 417, 176, 'sig', 'sig'); f.line(402, 166, 168, 292, 'rd', 'rd');
    f.dot(150, 300, 11); f.text(150, 335, 'thread A', 'halo'); f.dot(440, 335, 11); f.text(440, 370, 'thread B', 'halo');
    f.box(256, 108, 24); f.text(256, 84, 'cell x', 'halo'); f.box(415, 160, 24); f.text(415, 136, 'cell y', 'halo');
    f.text(170, 205, 'a write', 's halo'); f.text(330, 180, 'news of it', 's halo');
  },

  distance() { // seen from above: A with x and B with y at distance 1; writes at 0 and .15, reads at .5 and .65
    const f = new Fig('#f-distance', 560, 420, 'Two threads far apart, each beside its own cell, and rings of news spreading from both');
    const P = {A: [165, 190], B: [395, 190]}, W = {A: 0, B: .15}, R = {A: .5, B: .65}, own = {A: 'x', B: 'y'}, U = 230;
    const ops = [op('A', W.A, 'W', 'x', 1), op('A', R.A, 'R', 'y'), op('B', W.B, 'W', 'y', 1), op('B', R.B, 'R', 'x')], side = {A: 0, B: 1, x: 0, y: 1};
    const v = simulate(ops, (p, q) => Math.abs(side[p] - side[q])), got = {A: v[1], B: v[3]};
    on(['di-t'], () => {
      const t = val('di-t'); f.clear();
      for (const k of 'AB') if (t > W[k]) f.add('circle', {cx: P[k][0], cy: P[k][1], r: (t - W[k]) * U, style: `fill:none;stroke:var(--${k === 'A' ? 'sig' : 'long'});stroke-width:3`});
      for (const k of 'AB') { const [x, y] = P[k], s = k === 'A' ? -1 : 1, other = own[k === 'A' ? 'B' : 'A']; f.dot(x, y, 12); f.box(x + s * 34, y, 26); f.text(x + s * 34, y + 5, own[k], 'm').setAttribute('style', 'fill:var(--bg)');
        f.text(x, y - 34, 'Thread ' + k, 'halo'); f.text(x, y + 45, t >= W[k] ? `${own[k]} ← 1` : ' ', 'm halo'); f.text(x, y + 72, t >= R[k] ? `${other} → ${got[k]}` : ' ', 'm halo'); }
      $('#di-out').textContent = t < W.B ? 'A has written x.' : t < R.A ? 'Both have written. The news is on its way.' : t < R.B ? `A has read y and got ${got.A}.` : t < 1 ? 'Both have read 0.' : 'Now the news arrives. Both have already read 0.';
    });
    const c = document.createElement('figcaption'); c.textContent = 'Seen from above. The rings are the news of the two writes.'; $('#f-distance').append(c);
  },

  signal() { // on a line: A at 0, cell x at 4, B at 7.5; A writes at time 1
    const f = new Fig('#f-signal', 560, 520, 'Time upwards. A write of A travels to the cell x, and a read of B looks back to it'), X = p => 95 + p * 50, T = t => 480 - t * 38, w = 1, land = 5;
    on(['si-t'], () => {
      const t = val('si-t'), seen = t - 3.5, r = simulate([op('A', w, 'W', 'x', 1), op('B', t, 'R', 'x')], (p, q) => { const at = {A: 0, x: 4, B: 7.5}; return Math.abs(at[p] - at[q]); })[1]; f.clear();
      f.line(30, 495, 30, 45, 'ax', 'ink'); f.text(30, 32, 'time', 's'); f.line(30, 495, 540, 495, 'ax', 'ink'); f.text(515, 514, 'place', 's');
      f.line(X(0), 492, X(0), 50, 'th'); f.line(X(7.5), 492, X(7.5), 50, 'th'); f.text(X(0), 36, 'thread A'); f.text(X(4), 36, 'cell x'); f.text(X(7.5), 36, 'thread B');
      f.line(X(4), 492, X(4), T(land), 'th').setAttribute('style', 'stroke:var(--line);stroke-width:9'); f.line(X(4), T(land), X(4), 50, 'th').setAttribute('style', 'stroke:var(--cell);stroke-width:9');
      f.text(X(4) + 13, T(1.2), 'x = 0', 's halo', 'start'); f.text(X(4) + 13, T(10.3), 'x = 1', 's halo', 'start');
      f.line(X(0), T(w), X(4), T(land), 'sig', 'sig'); f.line(X(4 + Math.max(0, -.3 - seen)), T(Math.max(seen, -.3)), X(7.5), T(t), 'rd', 'rd');
      f.dot(X(0), T(w), 7, 'w'); f.text(X(0) - 12, T(w) - 10, 'x ← 1', 'm halo', 'end'); f.dot(X(7.5), T(t), 7, 'r'); f.text(X(7.5) - 14, T(t) + 5 + (t > 10 ? 14 : 0), 'x → ' + r, 'm halo', 'end');
      f.text(X(4) - 14, T(land) - 8, 'lands', 's halo', 'end');
      $('#si-out').textContent = r ? 'This news left the cell after the landing. B reads 1.' : t > land ? 'Cell x already holds 1, but this news left it before the landing. B reads 0.' : 'The write has not landed yet. B reads 0.';
    });
  },

  shared() { // above: A at distance 3 and B at distance 2 from the place of all cells. Below: the same as store buffers
    const f = new Fig('#f-shared', 560, 480, 'Above, writes travelling to a place with all cells. Below, the same writes in the store buffers of a processor');
    const ops = [['A', 0, 'x', 1], ['A', 1, 'y', 1], ['B', .5, 'y', 2], ['B', 1.5, 'x', 2]].map(([th, t, l, v]) => ({th, t, l, v, land: t + (th === 'A' ? 3 : 2)})), U = 72, C = 300;
    on(['bu-t'], () => {
      const t = val('bu-t'); f.clear(); const mem = l => { const w = ops.filter(o => o.l === l && o.land <= t).sort((a, b) => a.land - b.land); return w.length ? w.at(-1).v : 0; };
      const cell = (x, y, l) => { f.add('rect', {x: x - 30, y: y - 15, width: 60, height: 30, rx: 4, class: 'cell'}); f.text(x, y + 5, `${l} = ${mem(l)}`, 'on-dark'); };
      f.text(20, 30, 'In space', '', 'start'); const A = C - 3 * U, B = C + 2 * U + 30; f.line(A, 110, B, 110, 'ax');
      cell(C, 92, 'x'); cell(C, 128, 'y'); for (const [n, x] of [['A', A], ['B', B]]) { f.dot(x, 110, 11); f.text(x, 78, 'Thread ' + n, 'halo'); }
      for (const o of ops) if (t >= o.t && t < o.land) { const q = (t - o.t) / (o.land - o.t), x0 = o.th === 'A' ? A + 12 : B - 12, x1 = o.th === 'A' ? C - 34 : C + 34, x = x0 + (x1 - x0) * q; f.dot(x, 110, 7, 'w'); f.text(x, 110 + (o === ops[0] || o === ops[2] ? -16 : 28), `${o.l} ← ${o.v}`, 'm halo'); }
      f.line(20, 195, 540, 195, 'ax'); f.text(20, 230, 'In a processor', '', 'start');
      for (const [n, x] of [['A', 100], ['B', 460]]) { f.dot(x, 268, 11); f.text(x + (n === 'A' ? -20 : 20), 273, n, '', n === 'A' ? 'end' : 'start'); f.add('rect', {x: x - 48, y: 292, width: 96, height: 66, rx: 6, class: 'ax'}).setAttribute('style', 'fill:var(--card);stroke:var(--ink)');
        ops.filter(o => o.th === n && t >= o.t && t < o.land).forEach((o, i) => f.text(x, 345 - i * 26, `${o.l} ← ${o.v}`, 'm')); f.text(x, 378, 'store buffer', 's'); f.line(x, 388, n === 'A' ? 222 : 338, 430, 'sig', 'sig'); }
      f.add('rect', {x: 228, y: 408, width: 104, height: 44, rx: 6, class: 'cell'}); f.text(280, 435, `x = ${mem('x')}   y = ${mem('y')}`, 'on-dark'); f.text(280, 472, 'memory', 's');
    });
  },

  owner() { // the direct way against the way through B
    const f = new Fig('#f-owner', 560, 450, 'Threads A, B and C in the plane, all draggable, with the direct way from A to C and the way through B'), P = [[110, 250], [300, 90], [460, 260]], D = (i, j) => Math.hypot(P[i][0] - P[j][0], P[i][1] - P[j][1]) / 50;
    const draw = () => { f.clear(); const direct = D(0, 2), by = D(0, 1) + D(1, 2); f.line(...P[0], ...P[1], 'sig'); f.line(...P[1], ...P[2], 'sig'); f.line(...P[0], ...P[2], 'lg');
      P.forEach((p, i) => { if (i < 2) { f.box(p[0] - 26, p[1], 22); f.text(p[0] - 26, p[1] + 5, 'xy'[i], 'm').setAttribute('style', 'fill:var(--bg)'); } f.dot(p[0], p[1], 11).classList.add('drag'); f.text(p[0], p[1] + (i === 1 ? -20 : 32), 'ABC'[i], 'halo'); });
      const bar = (y, l, c, t) => { f.line(150, y, 150 + l * 20, y, c).setAttribute('style', 'stroke-width:9'); f.text(138, y + 5, t, '', 'end'); f.text(158 + l * 20, y + 5, fmt(l), 's', 'start'); }; bar(385, by, 'sig', 'by way of B'); bar(412, direct, 'lg', 'direct'); };
    draw(); draggable(f, () => P, (k, x, y) => { P[k] = [clamp(x, 50, 530), clamp(y, 40, 330)]; draw(); });
    const c = document.createElement('figcaption'); c.textContent = 'Drag the threads. The direct way is never longer.'; $('#f-owner').append(c);
  },

  allowed() {
    const f = new Fig(document.createElement('div'), 1100, 200, 'Arrangement of threads and cells');
    const c = [137, 412, 687, 962];
    f.box(c[0] - 14, 92, 18); f.box(c[0] + 14, 92, 18); f.dot(c[0] - 14, 118, 8); f.dot(c[0] + 14, 118, 8);
    f.box(c[1] - 12, 100, 18); f.box(c[1] + 12, 100, 18); f.add('rect', {x: c[1] - 30, y: 82, width: 60, height: 36, rx: 6, class: 'ax'});
    for (const [x, y] of [[-85, 30], [85, 45], [0, 180]]) { f.line(c[1] + x, y, c[1] + x * .38, 100 + (y - 100) * .32, 'sig', 'sig'); f.dot(c[1] + x, y, 8); }
    for (const [x, y] of [[-80, 60], [80, 60], [0, 170]]) { f.dot(c[2] + x, y, 8); f.box(c[2] + x + (x < 0 ? 20 : x > 0 ? -20 : 22), y, 18); }
    f.line(c[2] - 42, 64, c[2] - 6, 152, 'sig', 'sig'); f.line(c[2] - 46, 58, c[2] + 40, 58, 'sig', 'sig'); f.line(c[2] + 58, 74, c[2] + 28, 150, 'sig', 'sig');
    for (const [x, y] of [[-75, 50], [75, 150]]) f.dot(c[3] + x, y, 8);
    f.box(c[3] + 55, 40, 18); f.box(c[3] - 40, 165, 18);
    f.line(c[3] - 63, 49, c[3] + 42, 41, 'sig', 'sig'); f.line(c[3] + 57, 54, c[3] + 74, 136, 'sig', 'sig'); f.line(c[3] - 71, 62, c[3] - 45, 150, 'sig', 'sig'); f.line(c[3] - 27, 164, c[3] + 62, 151, 'sig', 'sig');
    panes('#allowed', f, c, 230, 200);
  },

  line() { // three pieces of news on a line; the last one to arrive at each place is the upper edge of the three wedges
    const f = new Fig('#f-line', 560, 450, 'Three events on a line with news running left and right, all draggable'), P = [[130, 330], [290, 380], [430, 300]], col = ['sig', 'cell', 'long'], L = 25, R = 535;
    const at = (i, x) => P[i][1] - .6 * Math.abs(x - P[i][0]);
    const draw = () => { f.clear(); f.line(12, 420, 12, 40, 'ax', 'ink'); f.text(12, 28, 'time', 's', 'start'); f.line(12, 420, 545, 420, 'ax', 'ink'); f.text(520, 440, 'place', 's');
      const seen = new Set(), who = x => { let b = 0; for (let i = 1; i < 3; i++) if (at(i, x) < at(b, x) - 1e-9) b = i; return b; }; let pts = [], cur = who(L);
      const flush = () => f.poly(pts, 'th').setAttribute('style', `stroke:var(--${col[cur]});stroke-width:7;stroke-linejoin:round`);
      P.forEach((p, i) => f.poly([[L, at(i, L)], p, [R, at(i, R)]], 'th').setAttribute('style', `stroke:var(--${col[i]});stroke-width:1.8`));
      for (let x = L; x <= R; x++) { const w = who(x); if (w !== cur) { flush(); pts = [pts.at(-1)]; cur = w; } pts.push([x, at(w, x)]); seen.add(w); } flush();
      P.forEach((p, i) => { f.dot(...p, 11, 'tc').setAttribute('style', `fill:var(--${col[i]})`); f.g.lastChild.classList.add('drag'); f.text(p[0], p[1] + 30, i + 1, 'halo'); });
      if (seen.size > 2) throw Error('line'); const s = [...seen].map(i => i + 1).sort();
      $('#li-out').textContent = s.length === 1 ? `Here only news ${s[0]} is ever last.` : `Here news ${s[0]} and news ${s[1]} are last at some places, and news ${6 - s[0] - s[1]} nowhere.`; };
    draw(); draggable(f, () => P, (k, x, y) => { P[k] = [clamp(Math.round(x), 45, 515), clamp(Math.round(y), 200, 385)]; draw(); });
    const c = document.createElement('figcaption'); c.textContent = 'Drag the three starts. The thick line shows when the last news arrives at each place, in the color of its thread.'; $('#f-line').append(c);
  },

  ask() {
    const f = new Fig('#f-ask', 680, 480, 'Left, a write after e is read before f. Right, a helper H on a line of its own writes c, the thread of e reads it before e, and the thread of f misses it after f');
    const lab = (x, y, s, c, left) => { f.dot(x, y, 6.5, c); f.text(x + (left ? -13 : 13), y + 5, s, c === 'tc' ? 'halo' : 'm halo', left ? 'end' : 'start'); };
    f.text(140, 24, 'f has heard of e'); f.text(490, 24, 'f has not heard of e');
    for (const [x, n] of [[85, ''], [200, ''], [380, 'H'], [480, ''], [595, '']]) { f.line(x, 455, x, 60, 'th'); f.text(x, 48, n, 's'); }
    f.line(85, 335, 200, 243, 'sig', 'sig'); lab(85, 380, 'e', 'tc', 1); lab(85, 335, 'a ← 1', 'w', 1); lab(200, 205, 'a → 1', 'r'); lab(200, 160, 'f', 'tc');
    f.line(380, 430, 480, 350, 'sig', 'sig'); f.line(480, 350, 595, 258, 'sig', 'sig'); f.line(480, 285, 595, 193, 'lg', 'long'); lab(380, 430, 'c ← 1', 'w', 1); lab(480, 325, 'c → 1', 'r', 1); lab(480, 285, 'e', 'tc', 1); lab(595, 340, 'f', 'tc'); lab(595, 296, 'c → 0', 'r');
    const c = document.createElement('figcaption'); c.textContent = 'Time runs upwards. Cell c is beside H, and a is beside its writer. Orange: news of a write. Purple: news of e, which comes too late for f, and later than the news of c.'; $('#f-ask').append(c);
  },

  relay() { // A at rest, z far off; x and y on the way to C by way of B
    const f = new Fig('#f-relay', 560, 470, 'Threads A, B, C and cells x, y, z in the plane, all draggable, with the way through x, B and y and the way through z'), N = 'AxByCz';
    let P = [[70, 230], [170, 250], [270, 225], [375, 250], [485, 230], [300, 45]]; const D = (i, j) => Math.hypot(P[i][0] - P[j][0], P[i][1] - P[j][1]) / 50;
    const draw = () => { f.clear(); const a = D(0, 1) + D(1, 2) + D(2, 3) + D(3, 4), b = D(0, 5) + D(5, 4);
      for (const i of [0, 1, 2, 3]) f.line(...P[i], ...P[i + 1], 'sig'); f.line(...P[0], ...P[5], 'lg'); f.line(...P[5], ...P[4], 'lg');
      P.forEach((p, i) => { const e = i % 2 ? f.box(p[0], p[1], 22) : f.dot(p[0], p[1], 11); e.classList.add('drag'); f.text(p[0], p[1] + (i === 5 ? -18 : 32), N[i], 'halo'); });
      f.add('rect', {x: 0, y: 352, width: 560, height: 118, style: 'fill:var(--bg)'});
      const bar = (y, l, c, t) => { f.line(150, y, 150 + l * 20, y, c).setAttribute('style', 'stroke-width:9'); f.text(138, y + 5, t, '', 'end'); f.text(158 + l * 20, y + 5, fmt(l), 's', 'start'); }; bar(375, a, 'sig', 'x, B and y'); bar(402, b, 'lg', 'z');
      f.text(280, 440, a < b - 1e-9 ? 'possible: the news passed on arrives first' : 'impossible: the news of z is never later', 'verdict'); };
    draw(); draggable(f, () => P, (k, x, y) => { P[k] = [clamp(x, 20, 540), clamp(y, 32, 310)]; draw(); });
    const c = document.createElement('figcaption'); c.textContent = 'Drag the threads and cells.'; $('#f-relay').append(c);
  },

  closedshape() {
    const f = new Fig('#f-closedshape', 560, 440, 'A small ball, a large ball, an egg, a thin ring and a thick ring'), st = 'fill:var(--shade);stroke:var(--ink);stroke-width:2';
    const ball = (x, y, r) => { f.add('circle', {cx: x, cy: y, r}).setAttribute('style', st); f.path(`M${x - r} ${y}A${r} ${r * .32} 0 0 0 ${x + r} ${y}`, 'ax').setAttribute('style', 'stroke:var(--soft)'); };
    ball(75, 115, 28); ball(200, 105, 58); f.text(130, 205, 'same shape');
    f.path('M430 40C475 40 495 100 495 125C495 160 465 178 430 178C395 178 365 160 365 125C365 100 385 40 430 40Z', '').setAttribute('style', st); f.path('M365 125A65 20 0 0 0 495 125', 'ax').setAttribute('style', 'stroke:var(--soft)'); f.text(430, 205, 'another shape');
    const ring = (x, y, R, r) => { const k = .5; f.add('ellipse', {cx: x, cy: y, rx: R + r, ry: (R + r) * k + r * .35}).setAttribute('style', st); const a = R - r, b = Math.max(6, (R - r) * k - r * .1);
      f.path(`M${x - a} ${y - 2}Q${x} ${y - 2 - 1.55 * b} ${x + a} ${y - 2}Q${x} ${y - 2 + 1.55 * b} ${x - a} ${y - 2}Z`, '').setAttribute('style', 'fill:var(--bg);stroke:var(--ink);stroke-width:2'); };
    ring(145, 325, 88, 13); f.text(145, 420, 'a thin doughnut'); ring(415, 325, 70, 36); f.text(415, 420, 'a thick one, another shape');
  },

  small() { // an equilateral triangle on the unit sphere, and the same one enlarged to a fixed size
    const f = new Fig('#f-small', 580, 400, 'A triangle on a globe, and beside it the same triangle magnified'), G = space(1), O = [150, 190], R = 125;
    on(['sm-s'], () => {
      const r = val('sm-s'), V = [0, 1, 2].map(k => G.polar(r, Math.PI / 2 + k * 2 * Math.PI / 3)), s = G.d(V[0], V[1]), sum = 3 * Math.acos(Math.cos(s) / (1 + Math.cos(s))) * 180 / Math.PI; f.clear();
      const c = .8, pr = u => { const y = u[2] * Math.cos(c) - u[0] * Math.sin(c) * 0, a = u[0], b = u[2]; return [O[0] + R * (u[1]), O[1] - R * (b * Math.cos(.45) + a * Math.sin(.45))]; };
      f.add('circle', {cx: O[0], cy: O[1], r: R}).setAttribute('style', 'fill:var(--shade);stroke:var(--ink);stroke-width:2');
      for (const h of [-.9, -.45, 0, .45, .9]) { const ps = [...Array(49)].map((_, i) => { const l = -Math.PI / 2 + Math.PI * i / 48; return [Math.cos(h) * Math.cos(l), Math.cos(h) * Math.sin(l), Math.sin(h)]; }).filter(u => u[0] * Math.cos(.45) - u[2] * Math.sin(.45) > 0); f.poly(ps.map(pr), 'ax').setAttribute('style', 'stroke:var(--soft);opacity:.5'); }
      const E = [[0, 1], [1, 2], [2, 0]].map(([i, j]) => G.path(V[i], V[j], 30)); f.poly(E.flat().map(pr), 'sig', true).setAttribute('style', 'fill:var(--shade);stroke-width:3');
      f.poly(E.flat().map(u => { const [x, y] = G.toPolar(u); return [430 + x / r * 125, 215 - y / r * 125]; }), 'sig', true).setAttribute('style', 'fill:var(--shade);stroke-width:4');
      f.text(150, 360, 'on the globe'); f.text(430, 360, 'magnified'); $('#sm-out').textContent = `The angles add up to ${fmt(sum, sum < 181 ? 2 : 0)}°.`;
    });
  },

  setting() {
    const f = new Fig('#f-setting', 560, 400, 'A write travelling to a cell and a read looking at the cell’s past');
    f.text(280, 40, 'A write'); f.dot(90, 100, 10); f.text(90, 132, 'thread'); f.box(460, 100, 24); f.text(460, 132, 'cell x');
    f.line(108, 100, 440, 100, 'sig', 'sig'); f.text(275, 88, 'x ← 1 on its way', 's'); f.text(275, 122, 'takes as long as the distance', 's');
    f.line(40, 185, 520, 185);
    f.text(280, 225, 'A read'); f.dot(90, 290, 10); f.text(90, 322, 'thread'); f.box(460, 290, 24); f.text(460, 322, 'cell x');
    f.line(440, 290, 108, 290, 'rd', 'rd'); f.text(275, 278, 'what x was a moment ago', 's'); f.text(275, 312, 'just as old as the distance', 's');
    f.text(280, 375, 'Farther away means later to arrive and older to look at.', 's');
  },

  sb() {
    const f = new Fig('#f-sb', 560, 560, 'Spacetime diagram of the store buffering program');
    const T = t => 440 - t * 28, X = x => 130 + x * 50;
    on(['sb-d', 'sb-w', 'sb-s'], () => {
      const d = val('sb-d'), w = val('sb-w'), s = val('sb-s'), b = X(d);
      const ops = [op('A', 0, 'W', 'x', 1), op('A', w, 'R', 'y'), op('B', s, 'W', 'y', 1), op('B', s + w, 'R', 'x')];
      const at = {A: 0, B: d, x: 0, y: d}, r = simulate(ops, (p, q) => Math.abs(at[p] - at[q]));
      f.clear();
      f.line(40, 525, 40, 60, 'ax', 'ink'); f.text(40, 45, 'time', 's'); f.line(40, 525, 520, 525, 'ax', 'ink'); f.text(500, 548, 'place', 's');
      f.line(X(0), 520, X(0), 65, 'th'); f.line(b, 520, b, 65, 'th');
      const near = d < 1.4;
      f.text(X(0) - (near ? 18 : 0), 48, 'A, with x'); f.text(b + (near ? 34 : 0), near ? 28 : 48, 'B, with y');
      if (d > 0) {
        f.line(X(0), T(0), b, T(d), 'sig'); f.line(b, T(s), X(0), T(s + d), 'sig');
        f.line(b, T(w - d), X(0), T(w), 'rd', 'rd'); f.line(X(0), T(s + w - d), b, T(s + w), 'rd', 'rd');
      }
      const lab = (x, t, txt, c, left) => { f.dot(x, T(t), 6.5, c); f.text(x + (left ? -14 : 14), T(t) + 5, txt, 'm halo', left ? 'end' : 'start'); };
      lab(X(0), 0, 'x ← 1', 'w', 1); lab(X(0), w, 'y → ' + r[1], 'r', 1); lab(b, s, 'y ← 1', 'w'); lab(b, s + w, 'x → ' + r[3], 'r');
      const names = {'0,0': 'needs distance', '0,1': '', '1,0': '', '1,1': ''};
      $('#sb-out').innerHTML = Object.keys(names).map(k => `<span class="${k === r[1] + ',' + r[3] ? 'on' : ''}">r1 = ${k[0]}, r2 = ${k[2]}</span>`).join('');
    });
    const leg = document.createElement('figcaption');
    leg.innerHTML = 'Solid orange: news of a write. Each cell is beside its writer, so the write lands at once. Dashed blue: the news that arrives at a thread just when it reads.';
    $('#f-sb').append(leg);
  },

  mp() {
    const f = new Fig('#f-mp', 560, 470, 'Threads A and B and cells x and y in the plane, all draggable');
    let P; const start = [[130, 270], [430, 270], [280, 90], [290, 300]], names = ['A', 'B', 'x', 'y'];
    const D = (i, j) => Math.hypot(P[i][0] - P[j][0], P[i][1] - P[j][1]) / 50;
    const draw = () => {
      f.clear(); const lx = D(0, 2) + D(2, 1), ly = D(0, 3) + D(3, 1), ab = D(0, 1), ok = ly < lx - 1e-9;
      const cx = (P[0][0] + P[1][0]) / 2, cy = (P[0][1] + P[1][1]) / 2, a = lx * 25, c = ab * 25, ang = Math.atan2(P[1][1] - P[0][1], P[1][0] - P[0][0]) * 180 / Math.PI;
      f.add('ellipse', {cx, cy, rx: a, ry: Math.sqrt(Math.max(0, a * a - c * c)), transform: `rotate(${ang} ${cx} ${cy})`, class: 'shade'});
      const seg = (i, j, c) => { const h = Math.hypot(P[j][0] - P[i][0], P[j][1] - P[i][1]); if (h > 1) f.line(P[i][0], P[i][1], P[j][0], P[j][1], c); };
      seg(0, 2, 'sig'); seg(2, 1, 'sig'); seg(0, 3, 'lg'); seg(3, 1, 'lg');
      P.forEach((p, i) => { const e = i < 2 ? f.dot(p[0], p[1], 11) : f.box(p[0], p[1], 22); e.classList.add('drag');
        f.text(p[0] + (i === 3 ? 22 : i === 2 ? -22 : 0), p[1] + (i < 2 ? 31 : i === 2 ? -16 : -16), names[i], 'halo'); });
      f.add('rect', {x: 0, y: 388, width: 560, height: 90, style: 'fill:var(--bg)'});
      const bar = (y, l, c, t) => { f.line(70, y, 70 + l * 26, y, c).setAttribute('style', 'stroke-width:9'); f.text(58, y + 5, t, '', 'end'); f.text(78 + l * 26, y + 5, fmt(l), 's', 'start'); };
      bar(408, lx, 'sig', 'x'); bar(432, ly, 'lg', 'y');
      f.text(280, 462, ok ? 'possible: the news of y can overtake' : 'impossible: the news of x is never later', 'verdict');
    };
    const set = k => { P = start.map(p => [...p]);
      if (k === 'owner') { P[2] = [130, 270]; P[3] = [130, 270]; } if (k === 'one') { P[2] = [280, 150]; P[3] = [280, 150]; } draw(); };
    document.querySelectorAll('[data-mp]').forEach(b => b.onclick = () => set(b.dataset.mp));
    const cap = document.createElement('figcaption'); cap.textContent = 'If y is inside the shaded oval, the way through y is the shorter one.'; $('#f-mp').append(cap); set('far');
    draggable(f, () => P, (k, x, y) => { P[k] = [clamp(x, 20, 540), clamp(y, 30, 375)]; draw(); });
  },

  cone() {
    const f = new Fig('#f-cone', 560, 500, 'A light cone above and below one event');
    const cx = 280, cy = 255, H = 185, R = 185, e = .26;
    for (const s of [-1, 1]) {
      const y = cy + s * H;
      f.path(`M${cx} ${cy}L${cx - R} ${y}A${R} ${R * e} 0 0 ${s < 0 ? 1 : 0} ${cx + R} ${y}Z`, 'shade').setAttribute('style', s > 0 ? 'fill:var(--rd);fill-opacity:.12' : 'fill-opacity:1');
      const k = s < 0 ? 'stroke:var(--sig);stroke-width:2' : 'stroke:var(--rd);stroke-width:2';
      f.line(cx, cy, cx - R, y).setAttribute('style', k); f.line(cx, cy, cx + R, y).setAttribute('style', k);
      for (const q of [1 / 3, 2 / 3, 1]) f.add('ellipse', {cx, cy: cy + s * H * q, rx: R * q, ry: R * q * e, class: 'ax', style: k + ';stroke-width:1.3'});
    }
    f.dot(cx, cy, 7); f.text(cx + 16, cy + 5, 'the clap', 'halo', 'start');
    f.text(cx, cy - 118, 'can have heard it', 'halo'); f.text(cx, cy + 128, 'it can have heard of', 'halo');
    f.text(70, cy + 5, 'neither', 's'); f.text(490, cy + 5, 'neither', 's');
    f.line(28, 470, 28, 40, 'ax', 'ink'); f.text(28, 28, 'time', 's');
    const cap = document.createElement('figcaption'); cap.textContent = 'Space is a plane here. Each ring is where the news is at one moment.'; $('#f-cone').append(cap);
  },

  clocks() {
    const f = new Fig('#f-clocks', 560, 520, 'Events on a line with their two light-cone coordinates');
    const X = x => 280 + x * 40, T = t => 480 - t * 40; let p = [-1, 3];
    const Q = [['Q', 2, 8], ['R', 3, 4], ['S', -3, 9]];
    const draw = () => {
      f.clear();
      for (let k = -14; k <= 24; k += 2) for (const s of [1, -1]) {
        const pts = []; for (const x of [-6.4, 6.4]) pts.push([X(x), T(k + s * x)]);
        f.poly(pts, 'ax').setAttribute('style', 'opacity:.75'); }
      f.path(`M${X(p[0])} ${T(p[1])}L${X(p[0] - 14)} ${T(p[1] + 14)}L${X(p[0] + 14)} ${T(p[1] + 14)}Z`, 'shade');
      const lab = (n, x, t, c) => { f.dot(X(x), T(t), 7, c); f.text(X(x) + 12, T(t) - 8, `${n} (${fmt(t - x, 0)}, ${fmt(t + x, 0)})`, 'halo', 'start'); };
      Q.forEach(q => lab(...q, 'tc')); lab('P', ...p, 'w'); f.g.lastChild.previousSibling.classList.add('drag');
      $('#ck-out').innerHTML = Q.map(([n, x, t]) => { const u = [p[1] - p[0], p[1] + p[0]], v = [t - x, t + x], ok = u[0] <= v[0] && u[1] <= v[1];
        return `<div>${n} ${ok ? '<b>can</b>' : 'cannot'} have heard of P: (${u}) ${ok ? '≤' : '≰'} (${v})</div>`; }).join('');
    };
    draw(); draggable(f, () => [[X(p[0]), T(p[1])]], (k, x, y) => { p = [clamp(Math.round((x - 280) / 40), -5, 4), clamp(Math.round((480 - y) / 40), 0, 11)]; draw(); });
    const c = document.createElement('figcaption'); c.textContent = 'Space is left to right, time is upwards. The grid lines are signals to the left and to the right.'; $('#f-clocks').append(c);
  },

  nine() {
    const f = new Fig('#f-nine', 560, 480, 'Three threads at the corners of a triangle, each cell at the middle of a side');
    const C = [[280, 70], [90, 400], [470, 400]], loc = {x: [280, 400], y: [375, 235], z: [185, 235]};
    const prog = ['xyz', 'yzx', 'zxy'], ops = [], unit = 190;               // side of the triangle is 2
    prog.forEach((ls, i) => [...ls].forEach((l, k) => { const t = k / 10, d = Math.hypot(C[i][0] - loc[l][0], C[i][1] - loc[l][1]) / unit; ops.push({i, l, t, land: t + d}); }));
    on(['nine-t'], () => {
      const t = val('nine-t'); f.clear(); f.poly(C, 'ax', 1);
      for (const o of ops) if (t >= o.t && t < o.land) { const q = (t - o.t) / (o.land - o.t), a = C[o.i], b = loc[o.l], x = a[0] + (b[0] - a[0]) * q, y = a[1] + (b[1] - a[1]) * q;
        f.line(a[0], a[1], x, y, 'sig').setAttribute('style', 'opacity:.35'); f.dot(x, y, 12, 'w'); f.text(x, y + 5, o.i + 1, 'on-dark'); }
      C.forEach((c, i) => { f.dot(...c, 11); f.text(c[0], c[1] + (i ? 32 : -20), 'Thread ' + (i + 1)); });
      for (const l in loc) { const got = ops.filter(o => o.l === l && o.land <= t).sort((a, b) => a.land - b.land), v = got.length ? got.at(-1).i + 1 : 0;
        f.add('rect', {x: loc[l][0] - 32, y: loc[l][1] - 17, width: 64, height: 34, rx: 4, class: 'cell'}); f.text(loc[l][0], loc[l][1] + 5, `${l} = ${v}`, 'on-dark'); }
      f.text(280, 466, t >= 1.74 ? 'Everything has arrived: x = 1, y = 2, z = 3.' : `time ${fmt(t, 2)}`, 's');
    });
  },

  four() { // distance to z along a shortest path from p to q, between the two bounds that the triangle inequality gives
    const f = new Fig('#f-four', 600, 470, 'A walk along a shortest path, and the distance to a fixed place during the walk'), O = [300, 105], on1 = (R, L) => a => { const t = a * 2 * Math.PI / L; return [O[0] + R * Math.sin(t), O[1] - R * Math.cos(t)]; };
    const seg = (a, b, L) => t => [a[0] + (b[0] - a[0]) * t / L, a[1] + (b[1] - a[1]) * t / L];
    const ring = on1(80, 10), r8 = on1(66, 8), W = {
      tree: {L: 4, walk: seg([180, 160], [420, 160], 4), d: t => Math.abs(t - 1.7) + 1.5, z: [282, 70], back: () => f.line(282, 160, 282, 70, 'th')},
      circle: {L: 4, walk: t => ring(t + 3), d: t => { const a = Math.abs(t + 3 - .4); return Math.min(a, 10 - a); }, z: ring(.4), back: () => f.add('circle', {cx: O[0], cy: O[1], r: 80, class: 'th'})},
      plane: {L: 4, walk: seg([180, 165], [420, 165], 4), d: t => Math.hypot(t - 1.7, 1.5), z: [282, 75], back: () => 0},
      branch: {L: 5, walk: t => t < 1 ? [O[0] + 66 + 52 * (1 - t), O[1]] : r8(t + 1), d: t => t < 1 ? 2 - t : Math.min(t, 8 - t), z: r8(1), back: () => { f.add('circle', {cx: O[0], cy: O[1], r: 66, class: 'th'}); f.line(O[0] + 66, O[1], O[0] + 118, O[1], 'th'); }}};
    on(Object.keys(W).map(k => 'fo-' + k), () => {
      const k = Object.keys(W).find(k => $('#fo-' + k).checked), {L, walk, d, z, back} = W[k], N = 120, ts = [...Array(N + 1)].map((_, i) => L * i / N); f.clear();
      const lo = t => Math.max(d(0) - t, d(L) - L + t), hi = t => Math.min(d(0) + t, d(L) + L - t), X = t => 90 + t * 440 / L, Y = v => 425 - v * 31;
      back(); f.poly(ts.map(walk), 'sig').setAttribute('style', 'stroke-width:4.5');
      for (const [t, n] of [[0, 'p'], [L, 'q']]) { const [a, b] = walk(t); f.dot(a, b, 6); f.text(a + (a < 300 ? -16 : 16), b + 5, n, 'halo'); }
      f.dot(...z, 8, 'w'); f.text(z[0] + (k === 'branch' ? 16 : 18), z[1] - 8, 'z', 'halo');
      f.line(90, Y(0), 545, Y(0), 'ax', 'ink'); f.line(90, Y(0), 90, Y(6.3), 'ax', 'ink'); f.text(320, 455, 'steps from p to q', 's'); const v = f.text(66, Y(3), 'distance to z', 's'); v.setAttribute('transform', `rotate(-90 66 ${Y(3)})`);
      f.poly([...ts.map(t => [X(t), Y(lo(t))]), ...ts.toReversed().map(t => [X(t), Y(hi(t))])], 'shade', 1);
      f.poly(ts.map(t => [X(t), Y(d(t))]), 'sig').setAttribute('style', 'stroke-width:4.5');
      const V = ts.every(t => Math.abs(d(t) - lo(t)) < 1e-9), R = ts.every(t => Math.abs(d(t) - hi(t)) < 1e-9), m = ts.some(t => d(t) > lo(t) + 1e-6 && d(t) < hi(t) - 1e-6);
      f.text(320, 222, V ? 'on the V all the way' : R ? 'on the roof all the way' : m ? 'strictly between: the 12 operations are possible' : 'error', '');
    });
    const cap = document.createElement('figcaption'); cap.textContent = 'Above: the walk from p to q, in orange. Below: the distance to z during the walk. The shaded area is what the triangle inequality leaves open.'; $('#f-four').append(cap);
    const at = {A: [0, 12], B: [13, 0], C: [0, 84], x: [0, 84], y: [0, 0], z: [35, 0]}, ok = !!fits(['Rx1 Ry0 Ry2 Rz1', 'Rx1 Ry0 Rz1 Wy2', 'Wy1 Wz1 Wz2 Wx1'], (t, c) => Math.hypot(at[t][0] - at[c][0], at[t][1] - at[c][1]), .02);
    $('#fo-out').textContent = 'In the plane put y at (0, 0), z at (35, 0), B at (13, 0), A at (0, 12), and C and x at (0, 84). ' + (ok ? 'Then every read can return its value.' : 'Error.');
    $('#sh-prog').innerHTML = Object.entries({A: 'Ro2 Wo3 Ro4 Wo6 Wx1 Rx2 Wz2 Wx3 Wo8 Rx4', B: 'Wo2 Wo4 Wx2 Wy1 Ro6 Wo7 Ro8 Wo9 Ry2 Ro10', C: 'Wy2 Wo1 Ro2 Wx4 Wo5 Ro6 Wo10 Wz1 Rz2'})
      .map(([t, p]) => `<b>Thread ${t}</b>${p.split(' ').map(o => `${o[1]}\u00a0${o[0] === 'W' ? '←' : '→'}\u00a0${o.slice(2)}`).join('; ')}`).join('');
  },

  five() {
    const cv = document.createElement('canvas'), W = 640, H = 480, S = 32; cv.width = W; cv.height = H; const hold = document.createElement('div'); hold.className = 'hold'; hold.append(cv); $('#f-five').append(hold);
    cv.setAttribute('role', 'img'); cv.setAttribute('aria-label', 'Map coloured by whose news arrives first');
    const cap = document.createElement('figcaption'); cap.textContent = 'Drag the writers. A late writer’s region shrinks. A pair counts as touching if somewhere on this map those two are heard before all others.'; $('#f-five').append(cap);
    const c = cv.getContext('2d'), col = [[222, 151, 98], [112, 160, 205], [126, 184, 143], [201, 178, 96], [178, 141, 195]], N = 'ABCDE';
    const s = [[-4, 3, 0], [4, 3, 0], [0, -4, 0], [.5, 0, 1.1], [-.2, .1, .75]];
    $('#five-d').value = 1.1; $('#five-e').value = .75;
    const draw = () => {
      s[3][2] = val('five-d'); s[4][2] = val('five-e');
      const im = c.createImageData(W, H), seen = new Set(), who = new Uint8Array(W * H);
      for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
        let a = 0, b = 0, da = 1e9, db = 1e9; const X = (x - W / 2) / S, Y = (y - H / 2) / S;
        for (let i = 0; i < 5; i++) { const d = s[i][2] + Math.hypot(X - s[i][0], Y - s[i][1]); if (d < da) { db = da; b = a; da = d; a = i; } else if (d < db) { db = d; b = i; } }
        seen.add(Math.min(a, b) * 5 + Math.max(a, b)); const k = y * W + x; who[k] = a;
        const edge = (x && who[k - 1] !== a) || (y && who[k - W] !== a), p = edge ? [40, 45, 55] : col[a]; im.data.set([...p, 255], 4 * k);
      }
      c.putImageData(im, 0, 0); c.font = '500 17px Inter,system-ui,sans-serif'; c.textAlign = 'center';
      s.forEach((p, i) => { const x = W / 2 + p[0] * S, y = H / 2 + p[1] * S; c.fillStyle = '#1d2430'; c.beginPath(); c.arc(x, y, 5, 0, 7); c.fill(); c.fillText(N[i], x + 14, y - 7); });
      const miss = []; for (let i = 0; i < 5; i++) for (let j = i + 1; j < 5; j++) if (!seen.has(i * 5 + j)) miss.push(N[i] + N[j]);
      $('#five-out').innerHTML = `<span class="verdict">${10 - miss.length} of 10 pairs touch.</span> Missing: ${miss.join(', ') || 'none'}. In the plane at least one is always missing.`;
    };
    let k = -1; const at = e => { const r = cv.getBoundingClientRect(); return [((e.clientX - r.left) / r.width * W - W / 2) / S, ((e.clientY - r.top) / r.height * H - H / 2) / S]; };
    cv.addEventListener('pointerdown', e => { const [x, y] = at(e); let b = 1.2; s.forEach((p, i) => { const d = Math.hypot(p[0] - x, p[1] - y); if (d < b) { b = d; k = i; } }); if (k >= 0) cv.setPointerCapture(e.pointerId); });
    cv.addEventListener('pointermove', e => { if (k >= 0) { const [x, y] = at(e); s[k][0] = clamp(x, -9.5, 9.5); s[k][1] = clamp(y, -7, 7); draw(); } });
    cv.addEventListener('pointerup', () => k = -1); on(['five-d', 'five-e'], draw);
  },

  steady() {
    const f = new Fig('#f-steady', 600, 540, 'The same program in wind and in calm air');
    const T = t => 480 - t * 33;
    on(['st-v'], () => {
      const v = val('st-v'), ab = 4 / (1 + v), ba = 4 / (1 - v), sh = (ba - ab) / 2; f.clear();
      const tb = [1, 5.5], ta = [0, 4], vals = [];
      [[0, ab, ba, tb, 'in the wind'], [310, (ab + ba) / 2, (ab + ba) / 2, tb.map(t => t + sh), 'calm, B relabelled']].forEach(([o, dab, dba, b, title], side) => {
        const xa = o + 80, xb = o + 210;
        const ops = [op('A', ta[0], 'W', 'x', 1), op('A', ta[1], 'R', 'y'), op('B', b[0], 'W', 'y', 1), op('B', b[1], 'R', 'x')], home = {x: 'A', y: 'B'};
        const r = simulate(ops, (p, q) => { p = home[p] || p; q = home[q] || q; return p === q ? 0 : p === 'A' ? dab : dba; }); vals.push(r[1] + '' + r[3]);
        f.text(o + 145, 24, title); if (!side && v) f.text(o + 145, 42, v > 0 ? 'wind →' : '← wind', 's'); f.line(xa, 500, xa, 60, 'th'); f.line(xb, 500, xb, 60, 'th'); f.text(xa, 50, 'A', 's'); f.text(xb, 50, 'B', 's');
        f.line(xa, T(0), xb, T(dab), 'sig', 'sig'); f.line(xb, T(b[0]), xa, T(b[0] + dba), 'sig', 'sig');
        const lab = (x, t, s, c, l) => { f.dot(x, T(t), 6, c); f.text(x + (l ? -11 : 11), T(t) + 5, s, 'm halo', l ? 'end' : 'start'); };
        lab(xa, ta[0], 'x ← 1', 'w', 1); lab(xa, ta[1], 'y → ' + r[1], 'r', 1); lab(xb, b[0], 'y ← 1', 'w'); lab(xb, b[1], 'x → ' + r[3], 'r');
        f.text(o + 145, 526, `A to B ${fmt(dab)},  B to A ${fmt(dba)}`, 's');
      });
      if (vals[0] !== vals[1]) throw Error('steady');
    });
    const c = document.createElement('figcaption'); c.textContent = 'On each vertical line the order of dots and arriving signals is the same left and right. Only the spacing on B’s line has moved. Drawn as seen by the threads.'; $('#f-steady').append(c);
  },

  sagnac() {
    const f = new Fig('#f-sagnac', 520, 520, 'Two signals running around a rotating ring of four stations'); const R = 180, c = 260;
    const P = a => [c + R * Math.cos(a), c - R * Math.sin(a)];
    const draw = () => {
      const om = val('sg-o'), t = val('sg-t'); f.clear(); f.add('circle', {cx: c, cy: c, r: R + 34, class: 'ax', style: 'fill:var(--panel)'}); f.add('circle', {cx: c, cy: c, r: R, class: 'ax'});
      const home = [];
      for (const [s, cl] of [[1, 'sig'], [-1, 'lg']]) {
        const leg = legTime(s * om);
        home.push(4 * leg);
        for (let k = 0; k < 4 && t > k * leg; k++) {
          const a = P(s * k * Math.PI / 2 + om * k * leg), b = P(s * (k + 1) * Math.PI / 2 + om * (k + 1) * leg), q = Math.min(1, (t - k * leg) / leg);
          const e = [a[0] + (b[0] - a[0]) * q, a[1] + (b[1] - a[1]) * q]; f.line(...a, ...e, cl); if (q < 1) f.dot(...e, 8, s > 0 ? 'w' : '').setAttribute('style', s > 0 ? '' : 'fill:var(--long)');
        }
      }
      for (let k = 0; k < 4; k++) f.dot(...P(k * Math.PI / 2 + om * t), 10);
      const h = P(om * t); f.text(c + (h[0] - c) * .8, c + (h[1] - c) * .8 + 5, 'home', 'halo');
      f.text(c, c - 4, om === 0 ? 'at rest' : om > 0 ? 'turning ↺' : 'turning ↻', 's'); 
      $('#sg-out').innerHTML = `Orange (counter-clockwise) is home at ${fmt(home[0], 2)}. Purple (clockwise) is home at ${fmt(home[1], 2)}. ${Math.abs(om) < 1e-9 ? 'Without rotation they tie.' : `<b>${home[0] < home[1] ? 'Orange' : 'Purple'} wins</b>, running against the rotation.`}`;
    };
    on(['sg-o', 'sg-t'], draw); let run = 0; const cap = document.createElement('figcaption'); cap.textContent = 'Dots: where the stations are now. Corners of the lines: where a station was when the signal passed it.'; $('#f-sagnac').append(cap);
    $('#sg-play').onclick = () => { const me = ++run, t0 = performance.now(); const step = n => { if (me !== run) return; const t = (n - t0) / 900; $('#sg-t').value = t; draw(); if (t < 8) requestAnimationFrame(step); }; requestAnimationFrame(step); };
  },

  loop() {
    const f = new Fig('#f-loop', 520, 500, 'The two senses of the loop A x B y'); const c = 260, R = 165;
    const spot = {A: [c - R, c - 10], x: [c, c - R - 10], B: [c + R, c - 10], y: [c, c + R - 10]};
    on(['lp-o'], () => {
      const om = val('lp-o'), res = loopTest(om), a = res.first, b = res.second; f.clear();
      const arc = (p, q, r, cl, h, off) => { const [x1, y1] = spot[p], [x2, y2] = spot[q], mx = (x1 + x2) / 2, my = (y1 + y2) / 2, nx = mx - c, ny = my - (c - 10), n = Math.hypot(nx, ny), k = off;
        const cx = mx + nx / n * k, cy = my + ny / n * k, s = (u, v, w) => { const L = Math.hypot(w[0] - u, w[1] - v); return [u + (w[0] - u) / L * 26, v + (w[1] - v) / L * 26]; };
        const A = s(x1, y1, [cx, cy]), B = s(x2, y2, [cx, cy]); f.path(`M${A[0]} ${A[1]}Q${cx} ${cy} ${B[0]} ${B[1]}`, cl, h); };
      for (const [p, q] of [['A', 'x'], ['x', 'B'], ['B', 'y'], ['y', 'A']]) { arc(p, q, 0, 'lg', 'long', 62); arc(q, p, 0, 'sig', 'sig', -14); }
      f.svg.querySelectorAll('.lg').forEach(e => e.setAttribute('style', 'stroke:var(--rd)')); f.svg.querySelectorAll('[marker-end$="-long)"]').forEach(e => e.setAttribute('marker-end', 'url(#f-loop-rd)'));
      for (const n of 'AB') { f.dot(...spot[n], 13); f.text(spot[n][0] + (n === 'A' ? -26 : 26), spot[n][1] + 5, n); } for (const n of 'xy') { f.box(...spot[n], 24); f.text(spot[n][0], spot[n][1] + (n === 'x' ? -22 : 32), n); }
      f.text(c, c - 28, om === 0 ? 'at rest' : om > 0 ? 'turning ↺' : 'turning ↻'); f.text(c, c + 2, `blue sense takes ${fmt(a, 2)}`, 's'); f.text(c, c + 24, `orange sense takes ${fmt(b, 2)}`, 's');
      $('#lp-out').innerHTML = res.values ? `<span class="verdict">Possible.</span> The blue sense is faster. Running the program on a suitable schedule returned A: ${res.values[0]}, ${res.values[2]} and B: ${res.values[6]}, ${res.values[7]}.`
        : `<span class="verdict">Impossible.</span> The blue sense is ${om === 0 ? 'not faster, both tie' : 'slower'}. ${om === 0 ? '' : 'The mirror program, with x and y swapped, is possible instead.'}`;
    });
  },

  surfaces() {
    const f = new Fig(document.createElement('div'), 1100, 250, 'Two walkers on a curved or flat surface');
    const surf = [
      {n: 'positive: a globe', z: (x, y) => Math.sqrt(Math.max(0, 1 - x * x - y * y)) - 1, k: 1},
      {n: 'zero: flat ground', z: () => 0, k: 0},
      {n: 'negative: a saddle', z: (x, y) => .55 * (x * x - y * y), k: -1}];
    const L = 1.15, th = [-.55, .55], rot = -.45, tilt = .42;
    surf.forEach((s, i) => {
      const ox = 185 + i * 365, oy = [70, 105, 105][i], sc = 118;
      const pr = (x, y, z) => { const a = x * Math.cos(rot) - y * Math.sin(rot), b = x * Math.sin(rot) + y * Math.cos(rot); return [ox + a * sc, oy + b * sc * tilt - z * sc * .92]; };
      const g = (x, y) => { const e = 1e-4; return [(s.z(x + e, y) - s.z(x - e, y)) / 2 / e, (s.z(x, y + e) - s.z(x, y - e)) / 2 / e]; };
      const walk = a => { // geodesic from the centre
        if (s.k === 1) return [...Array(61)].map((_, j) => { const r = L * j / 60; return [Math.sin(r) * Math.cos(a), Math.sin(r) * Math.sin(a), Math.cos(r) - 1]; });
        let x = 0, y = 0, u = Math.cos(a), v = Math.sin(a); const out = [[0, 0, 0]], n = 600, h = L / n, c = s.k ? .55 : 0;
        for (let j = 1; j <= n; j++) { const [p, q] = g(x, y), A = -(2 * c * u * u - 2 * c * v * v) / (1 + p * p + q * q); u += A * p * h; v += A * q * h; x += u * h; y += v * h; if (j % 10 === 0) out.push([x, y, s.z(x, y)]); }
        return out; };
      const draw = (w, c, st) => { const e = f.poly(w.map(p => pr(...p)), c); if (st) e.setAttribute('style', st); return e; };
      for (let j = 0; j < 24; j++) draw(walk(j * Math.PI / 12), 'ax');
      for (const q of [20, 40, 60]) { const ring = [...Array(97)].map((_, j) => walk(j * Math.PI / 48)[q]); draw(ring, 'ax'); }
      const d = Math.PI / 2, W = th.map(t => walk(d + t)); W.forEach(w => { draw(w, 'sig', 'stroke-width:4'); const e = pr(...w.at(-1)); f.dot(...e, 6, 'w'); });
      const many = [...Array(41)].map((_, j) => walk(d + th[0] + (th[1] - th[0]) * j / 40)); // the straight path between them, close to the chord in polar coordinates
      const r0 = s.k === 1 ? sphChord(L, 1.1) : s.k === 0 ? flatChord(L, 1.1) : hypChord(L, 1.1);
      draw(r0.map(([r, a]) => { const w = walk(d + a), k = r / L * 60, j = Math.min(59, Math.floor(k)), t = k - j; return [0, 1, 2].map(m => w[j][m] * (1 - t) + w[j + 1][m] * t); }), 'lg', 'stroke-width:4');
      f.dot(...pr(0, 0, 0), 6); f.text(ox, 240, s.n);
    });
    panes('#surfaces', f, [185, 550, 915], 300, 250);
  },

  triangle() { // cells x and y fixed, B and C at x, A anywhere
    const f = new Fig('#f-triangle', 560, 400, 'Three places: cell x with threads B and C, cell y, and thread A, which can be dragged'), X = [120, 270], Y = [440, 270], W = ['Rx1 Wx3 Ry0 Wy2', 'Ry1 Wy3 Wx2', 'Wy1 Wx1']; let A = [330, 110];
    const len = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]) / 40, at = {x: X, y: Y, B: X, C: X};
    const draw = () => {
      f.clear(); at.A = A; const ax = len(A, X), ay = len(A, Y), xy = len(X, Y), s = [ax, ay, xy].map((v, i, a) => a[(i + 1) % 3] + a[(i + 2) % 3] - v), m = Math.min(...s), ok = !!fits(W, (t, c) => len(at[t], at[c]), Math.max(m, 1e-6) / 50);
      f.line(20, 270, 540, 270, 'ax').setAttribute('style', 'stroke-dasharray:4 5');
      f.line(...X, ...Y, 'th'); f.line(...X, ...A, 'sig'); f.line(...Y, ...A, 'lg');
      f.box(...X, 28); f.dot(X[0] - 6, X[1], 5); f.dot(X[0] + 6, X[1], 5); f.text(X[0], X[1] + 40, 'x, with B and C', 'halo'); f.box(...Y, 22); f.text(Y[0], Y[1] + 36, 'y', 'm halo');
      f.dot(...A, 11, 'w').classList.add('drag'); f.text(A[0], A[1] - 20, 'A', 'halo');
      const row = (why, l, r, i) => `<tr><td>${why}</td><td>${l} ${fmt([ax, ay, xy][i])}</td><td>${r} ${fmt([ax, ay, xy][i] + s[i])}</td><td class="${s[i] > 1e-6 ? 'y' : ''}">${s[i] > 1e-6 ? 'yes' : 'a tie'}</td></tr>`;
      $('#tr-tab').innerHTML = `<table class="grid"><tr><th>what the values show</th><th>shorter</th><th>longer</th><th></th></tr>${row('C wrote y first. A sees x = 1 and still y = 0.', 'A–x', 'A–y–x', 0)}${row('A’s first write is x, B’s is y, and both arrive last.', 'A–y', 'A–x–y', 1)}${row('B saw y = 1, then wrote x. A wrote x, then looked for y = 1 in vain. A’s x arrives last.', 'x–y', 'x–A–y', 2)}</table>`;
      $('#tr-out').innerHTML = `<span class="verdict">${ok ? 'Every read and both final values come out right.' : 'One place is between the others, so the result is impossible.'}</span>`;
    };
    draggable(f, () => [A], (k, x, y) => { A = [clamp(x, 30, 530), clamp(y, 45, 350)]; if (Math.abs(A[1] - 270) < 12) A[1] = 270; draw(); }); draw();
    const cap = document.createElement('figcaption'); cap.textContent = 'Drag A. Close to the dashed line it snaps onto it.'; $('#f-triangle').append(cap);
  },

  circle() { // a circle of length 10 with C at 0, A at -2 and B at 2.5. y walks around it to C and then up a side branch there
    const f = new Fig('#f-circle', 480, 400, 'A circle with a side branch, three threads and three cells, and the arcs of places by which news reaches A and B sooner than by y'), L = 10, R = 116, O = [240, 258], pos = {A: 8, B: 2.5, C: 0};
    const P = ['Rx2 Ry1 Rz0', 'Rz2 Ry1 Rx0', 'Wx1 Wz1 Wy1 Wy2 Wx2 Wz2'], arc = (p, q) => { const d = Math.abs(p - q) % L; return Math.min(d, L - d); }, U = 2 * Math.PI * R / L;
    const at = (a, r = 0) => { const t = a * 2 * Math.PI / L; return [O[0] + (R + r) * Math.sin(t), O[1] - (R + r) * Math.cos(t)]; }, lab = (p, n, c = 'halo') => f.text(p[0], p[1] + 5, n, c);
    const runs = ok => { const n = 500, v = [...Array(n)].map((_, i) => ok(i * L / n)), o = []; if (v.every(b => b)) return [[0, L]]; const s = v.indexOf(false); let a = null;
      for (let i = s; i <= s + n; i++) { const b = v[i % n]; if (b && a === null) a = i; if (!b && a !== null) { o.push([a * L / n, (i - 1) * L / n]); a = null; } } return o; };
    const band = (ok, r, c) => runs(ok).forEach(([a, b]) => { if (b - a < .03) return; f.poly([...Array(61)].map((_, i) => at(a + (b - a) * i / 60, r)), c).setAttribute('style', 'stroke-width:9;stroke-linecap:round'); });
    on(['ci-y'], () => {
      const u = val('ci-y'), h = Math.max(u, 0), y = Math.max(-u, 0), via = (t, r) => arc(pos[t], r) + arc(r, 0), vy = t => via(t, y) + 2 * h, near = t => r => via(t, r) < vy(t) - 1e-6; f.clear();
      f.add('circle', {cx: O[0], cy: O[1], r: R, class: 'th'}); f.line(...at(0), ...at(0, 1.2 * U), 'th');
      band(near('A'), 17, 'sig'); band(near('B'), -17, 'lg');
      const mid = (p, q) => { const o = runs(r => near(p)(r) && via(q, r) > vy(q) + 1e-6).sort((a, b) => b[1] - b[0] - a[1] + a[0])[0]; return o && o[1] - o[0] > .03 ? (o[0] + o[1]) / 2 % L : null; }, x = mid('A', 'B'), z = mid('B', 'A');
      for (const [r, n] of [[x, 'x'], [z, 'z']]) if (r !== null) { f.box(...at(r), 22); lab(at(r, 44), n, 'm halo'); }
      f.box(...at(y, h * U), 22); lab(h ? [O[0] - 26, at(0, h * U)[1]] : at(y, 44), 'y', 'm halo');
      for (const t of 'ABC') { f.dot(...at(pos[t]), 8); lab(at(pos[t], -44), t); }
      const d = (t, c) => { const r = {x, z}[c]; return c === 'y' ? arc(pos[t], y) + h : arc(pos[t], r); }, ok = x !== null && z !== null && !!fits(P, d, 1e-3);
      $('#ci-out').innerHTML = (ok ? '<code class="i">x</code> and <code class="i">z</code> both have room.' : x === null && z === null ? 'Neither <code class="i">x</code> nor <code class="i">z</code> has room.' : `<code class="i">${x === null ? 'z' : 'x'}</code> has room, but <code class="i">${x === null ? 'x' : 'z'}</code> has none.`) + ` <span class="verdict">${ok ? 'Every read gets its value.' : 'The result is impossible.'}</span>`;
    });
    const cap = document.createElement('figcaption'); cap.innerHTML = '<i class="key" style="background:var(--sig)"></i> Outer arc: the news reaches A sooner this way than by y. <i class="key" style="background:var(--long)"></i> Inner arc: the same for B.'; $('#f-circle').append(cap);
  },

  delays() {
    const [p, q] = document.querySelectorAll('#delays .pane'), f = new Fig(p, 520, 300, 'Boxes that take equally long to cross in an accelerating rocket');
    const U = 26, X = x => 260 + x * U, Z = z => 278 - z * U;
    for (let k = -1; k < 4; k++) { const s = 2 ** k; for (let x = Math.ceil(-7.5 / s) * s; x + s <= 7.5 + 1e-9; x += s) f.add('rect', {x: X(x), y: Z(2 * s), width: s * U, height: s * U, class: 'ax'}); }
    f.line(60, Z(0), 460, Z(0), 'th'); f.text(260, 293, 'floor side, thrust from below', 's');
    const a = 5, z = 1.2, r = Math.hypot(a, z), pts = [...Array(61)].map((_, i) => { const t = Math.atan2(z, a) + (Math.PI - 2 * Math.atan2(z, a)) * i / 60; return [X(r * Math.cos(t)), Z(r * Math.sin(t))]; });
    f.line(X(-a), Z(z), X(a), Z(z), 'rd'); f.poly(pts, 'sig'); f.dot(X(-a), Z(z), 7); f.dot(X(a), Z(z), 7);
    f.text(260, Z(r) - 8, `quickest path: ${fmt(Math.acosh(1 + 4 * a * a / 2 / z / z))}`, 'halo'); f.text(260, Z(z) - 7, `level path: ${fmt(2 * a / z)}`, 'halo');
    const g = new Fig(q, 521, 300, 'Three signals passing a mass, with dots at equal steps of delay'), n = v => (1 + .5 / v) ** 3 / (1 - .5 / v), step = 1.35;
    [1.9, 3.6, 5.6].forEach(b => { let x = -7.4, acc = 0, cnt = 0; const y = 232 - b * 32; g.line(230 - 7.4 * 28, y, 437, y, 'sig'); g.dot(230 + x * 28, y, 4.5, 'w');
      while (x < 7.4) { acc += n(Math.hypot(x, b)) * .002; x += .002; if (acc >= step) { acc -= step; g.dot(230 + x * 28, y, 4.5, 'w'); cnt++; } }
      g.text(450, y + 5, fmt(cnt * step + acc), '', 'start'); });
    g.dot(230, 240, 28, 'tc').setAttribute('style', 'fill:var(--ink)'); g.text(230, 291, 'mass'); g.text(450, 22, 'delay', 's', 'start');
  },

  positive() { // y, C, z on a straight line, and the row A, x, B at height h above it. The three places along the line are chosen to make the worst of the four routes as good as possible.
    const f = new Fig('#f-positive', 560, 330, 'A row of three parts above a line of three'), P = SEVENTEEN;
    on(['po-k', 'po-h'], () => {
      const K = Math.abs(val('po-k')) < 1e-9 ? 0 : val('po-k'), h = val('po-h'), G = space(K);
      const put = ([a, b, c]) => { const q = {A: G.above(a, h), B: G.above(b, h), C: G.above(c, 0), y: G.above(0, 0), z: G.above(3, 0)}; q.x = G.path(q.A, q.B, 2)[1]; return q; };
      const slack = q => { const d = s => G.d(q[s[0]], q[s[1]]); return [d('Ay') + d('By') - d('Ax') - d('Cx') - d('Cz') - d('Bz'), d('Ay') + d('By') - 3 * d('Ax') - 3 * d('Bx'), d('Az') + d('Cz') - d('Ay') - d('Cy'), d('Az') + d('By') - d('Ay') - d('Bz') - 2 * d('Cz')]; };
      let p = [1 + h * h / 8, 2 + h * h * 5 / 8, 2 - h * h / 4], best = Math.min(...slack(put(p)));
      for (let st = .1; st > 1e-5;) { let up = false; for (let i = 0; i < 27; i++) { const q = p.map((v, k) => v + st * (Math.floor(i / 3 ** k) % 3 - 1)), m = Math.min(...slack(put(q))); if (m > best + 1e-12) { best = m; p = q; up = true; } } if (!up) st *= .5; }
      const q = put(p), sl = slack(q), ok = !!fits(P, (t, c) => G.d(q[t], q[c]), Math.max(best, 1e-7) / 50); f.clear();
      const M = u => { const [s, t] = G.toStrip(u); return [55 + s * 150, 250 - t * 190]; }, draw = (a, b, c) => f.poly(G.path(q[a], q[b]).map(M), c);
      for (const [a, b] of ['Ay', 'Az', 'By', 'Bz', 'Cx']) draw(a, b, 'ax').setAttribute('style', 'stroke:var(--soft)');
      draw('y', 'z', 'th'); f.poly(G.path(G.above(p[0], 0), G.above(p[1], 0)).map(M), 'lg').setAttribute('style', 'stroke-width:6'); draw('A', 'B', 'sig').setAttribute('style', 'stroke-width:4');
      for (const c of 'xyz') { const [x, y] = M(q[c]); f.box(x, y, 20); f.text(x, y + (c === 'x' ? -18 : 30), c, 'm halo'); }
      for (const c of 'ABC') { const [x, y] = M(q[c]); f.dot(x, y, 9); f.text(x, y + (c === 'C' ? 31 : -18), c, 'halo'); }
      f.text(280, 40, `raised row ${fmt(G.d(q.A, q.B), 3)}, stretch below it ${fmt(p[1] - p[0], 3)}`, '');
      const row = (l, r, v) => `<tr><td>${l}</td><td>${r}</td><td class="${v > 1e-7 ? 'y' : ''}">${signed(v, 4)}</td></tr>`;
      $('#po-tab').innerHTML = `<table class="grid"><tr><th>shorter</th><th>longer</th><th>difference</th></tr>${row('A–x–C–z–B', 'A–y–B', sl[0])}${row('A–x–B, three times', 'A–y–B', sl[1])}${row('A–y–C', 'A–z–C', sl[2])}${row('A–y, B–z, and C–z twice', 'A–z, B–y', sl[3])}</table>`;
      $('#po-out').innerHTML = `<span class="verdict">${ok ? 'All four hold.' : K > 0 ? 'Not at this height. A lower row works.' : 'Not all four hold.'}</span> `;
    });
    const cap = document.createElement('figcaption'); cap.textContent = 'Circles are threads, squares are cells. Heights are drawn larger than they are. On a curved map shortest paths look bowed, as flight routes do.'; $('#f-positive').append(cap);
  },

  negative() {
    const f = new Fig('#f-negative', 560, 400, 'Three threads around a shared cell, almost on a straight line');
    on(['ne-k', 'ne-s'], () => {
      const K = Math.abs(val('ne-k')) < 1e-9 ? 0 : val('ne-k'), s = val('ne-s'), G = space(K), r = {A: 1, B: 4 - 2 * s * s / 3, C: 2 - s * s / 6}, a = {A: 0, B: s, C: Math.PI + s / 2}, q = {}; f.clear();
      for (const c of 'ABC') q[c] = G.polar(r[c], a[c] + 1e-9);
      const M = u => { const [x, y] = G.toPolar(u); return [200 + x * 80, 230 - y * 80]; }, o = [200, 230];
      f.line(20, 230, 540, 230, 'ax').setAttribute('style', 'stroke-dasharray:4 5');
      for (const c of 'ABC') f.line(...o, ...M(q[c]), 'lg');
      for (const [x, y] of ['AB', 'BC', 'CA']) f.poly(G.path(q[x], q[y], 40).map(M), 'sig');
      f.box(...o, 20); f.text(200, 262, 'o', 'm halo');
      for (const [c, dx, dy] of [['A', 4, 28], ['B', 0, -18], ['C', 0, 30]]) { const [x, y] = M(q[c]); f.dot(x, y, 9); f.text(x + dx, y + dy, c, 'halo'); }
      const D = [G.d(q.A, q.B), G.d(q.B, q.C), G.d(q.C, q.A)], R = [3 * r.A, 1.5 * r.B, 1.5 * r.C], good = D.map((v, i) => v > R[i] + 1e-7), tie = s === 0;
      const row = (l, i) => `<tr><td>${l}</td><td>${fmt(D[i], 4)}</td><td>${fmt(R[i], 4)}</td><td class="${good[i] && !tie ? 'y' : ''}">${tie ? 'a tie' : good[i] ? 'holds' : 'fails'}</td></tr>`;
      $('#ne-tab').innerHTML = `<table class="grid"><tr><th>demand</th><th>left</th><th>right</th><th></th></tr>${row('AB &gt; 3 × oA', 0)}${row('BC &gt; 1½ × oB', 1)}${row('CA &gt; 1½ × oC', 2)}</table>`;
      $('#ne-out').innerHTML = `<span class="verdict">${tie ? 'On a straight line all three are ties, whatever the curvature.' : good.every(Boolean) ? 'All three hold.' : K < 0 ? 'Too far out of line for so little curvature.' : 'At least one fails.'}</span>`;
    });
    const cap = document.createElement('figcaption'); cap.textContent = 'Purple: distances to the shared cell o. Orange: the sides. The map keeps distances and directions from o.'; $('#f-negative').append(cap);
    $('#ne-prog').innerHTML = Object.entries({A: 'WBA1 WO0 WCA1 WAC0 RO1 WO0 RAC1 RO1 WO0 RO1 WAB0 RAB1 WCA1 WAC0 RAC1', B: 'WCB1 WO0 WAB1 WBA0 RBA1 RO1 WO0 WCB1 WBC0 RBC1 RO1 WO0 RO1 WBC0 RBC1', C: 'WAC1 WO0 WBC1 WCB0 RO1 WO0 RCB1 WAC1 WCA0 RCA1 RO1 WO0 RO1 WCA0 RCA1 WBC1 WCB0 RCB1', 'H, a helper': 'WO1 WO1 WO1 WO1 WO1 WO1 WO1'})
      .map(([t, p]) => `<b>Thread ${t}</b>${p.split(' ').map(o => `${o.slice(1, -1).toLowerCase()}\u00a0${o[0] === 'W' ? '←' : '→'}\u00a0${o.at(-1)}`).join('; ')}`).join('') + '<b>Cells</b>o is the shared cell. The other six carry signals between two threads and are named after them.';
  },

  closed() { // a cylinder cut open. The loop has length 8; A, B, C, x, y, z sit at 0, 2, 5, 0, 6, 4 and y moves off it
    const f = new Fig('#f-closed', 560, 215, 'A cylinder cut open along a line, with six parts on a loop around it');
    on(['cd-h'], () => {
      const h = val('cd-h'), at = {A: [0, 0], B: [2, 0], C: [5, 0], x: [0, 0], y: [6, h], z: [4, 0]}, d = (p, q) => { const s = Math.abs(at[p][0] - at[q][0]); return Math.hypot(Math.min(s, 8 - s), at[p][1] - at[q][1]); };
      const slow = d('A', 'y') + d('B', 'y'), ok = !!fits(SEVENTEEN, d, Math.max(slow - 6, 1e-7) / 50), X = s => 40 + (s + 1) * 60, Y = t => 158 - t * 60; f.clear();
      f.add('rect', {x: X(-1), y: 34, width: 480, height: 172, class: 'shade', style: 'stroke:none'});
      for (const s of [-1, 7]) f.line(X(s), 34, X(s), 206, 'ax').setAttribute('style', 'stroke-dasharray:5 5');
      f.line(X(-1), Y(0), X(7), Y(0), 'th');
      f.line(X(2), Y(0), X(6), Y(h), 'lg'); f.line(X(6), Y(h), X(7), Y(h / 2), 'lg'); f.line(X(-1), Y(h / 2), X(0), Y(0), 'lg');
      f.box(X(0), Y(0), 26); f.dot(X(0), Y(0), 8); f.text(X(0), Y(0) + 34, 'A, x', 'halo');
      for (const c of 'BC') { f.dot(X(at[c][0]), Y(0), 9); f.text(X(at[c][0]), Y(0) + 32, c, 'halo'); }
      for (const c of 'yz') { f.box(X(at[c][0]), Y(at[c][1]), 20); f.text(X(at[c][0]), Y(at[c][1]) + (c === 'y' && h > .3 ? -18 : 32), c, 'm halo'); }
      f.text(280, 22, 'the left and right edges are the same line', 's');
      $('#cd-out').innerHTML = `A–x–C–z–B and three times A–x–B both take 6. A–y–B takes ${fmt(slow, 2)}. <span class="verdict">${ok ? 'Every read gets its value.' : 'On the loop itself the result is impossible.'}</span>`;
    });
    const cap = document.createElement('figcaption'); cap.textContent = 'A flat tube around the loop, cut open. Purple: the slow route A\u2060–\u2060y\u2060–\u2060B.'; $('#f-closed').append(cap);
  },

  wait() { // longest wait in the twelve operations, against the size D of the arrangement. Unit: the radius of curvature
    const f = new Fig('#f-wait', 640, 450, 'The longest wait against the size of the arrangement, for flat and hyperbolic space, a sphere, a circle and a tree'), X = d => 62 + d * 84, Y = w => 388 - w * 92;
    const S = [['Flat', 'ink', 6.2, d => (2 - Math.SQRT2) * d], ['Hyperbolic', 'long', 6.2, d => 2 * d - 4 * Math.asinh(Math.sinh(d / 2) / Math.SQRT2)], ['Sphere', 'rd', Math.PI, d => 2 * d - 4 * Math.asin(Math.sin(d / 2) / Math.SQRT2)], ['Circle', 'sig', Math.PI, d => Math.max(0, 2 * d - Math.PI)], ['Tree', 'cell', 6.2, () => 0]];
    const W = 2 * Math.log(2), pick = d => { $('#wa-d').value = d; draw(); };
    const draw = () => {
      const D = val('wa-d'); f.clear();
      for (let w = 1; w <= 3; w++) { f.line(X(0), Y(w), X(6.2), Y(w), 'ax').setAttribute('style', 'stroke:var(--line);stroke-width:1'); f.text(X(0) - 12, Y(w) + 5, w, 's', 'end'); }
      f.line(X(0), Y(0), X(6.2), Y(0), 'ax').setAttribute('style', 'stroke:var(--soft);stroke-width:1.2'); f.text(X(0) - 12, Y(0) + 5, 0, 's', 'end');
      for (const d of [2, 4, 6]) f.text(X(d), Y(0) + 24, d, 's'); f.text(X(3), Y(0) + 50, 'D, in radii of curvature', 's'); f.text(X(0) - 40, 22, 'longest wait', 's', 'start');
      f.line(X(3.1), Y(W), X(6.2), Y(W), 'ax').setAttribute('style', 'stroke:var(--long);stroke-width:1.2;stroke-dasharray:3 5'); f.text(X(6.2), Y(W) - 9, '1.39', 's halo', 'end');
      f.line(X(D), Y(0), X(D), Y(3.6), 'ax').setAttribute('style', 'stroke:var(--soft);stroke-width:1.2');
      for (const [n, c, m, w] of S) { const N = 90; f.poly([...Array(N + 1)].map((_, i) => [X(m * i / N), Y(w(m * i / N))]), 'th').setAttribute('style', `stroke:var(--${c});stroke-width:2.4;stroke-linejoin:round`);
        if (m < 4) f.dot(X(m), Y(w(m)), 4).setAttribute('style', `fill:var(--${c});stroke:none`); }
      f.text(X(2.52), Y(2.55), 'Sphere', 'halo', 'end'); f.text(X(1.98), Y(.42), 'Circle', 'halo', 'start'); f.text(X(5.1), Y(3.3), 'Flat', 'halo', 'end'); f.text(X(4.4), Y(1.1), 'Hyperbolic', 'halo', 'start'); f.text(X(5.4), Y(0) - 12, 'Tree', 'halo', 'start');
      for (const [n, c, m, w] of S) if (D <= m) f.dot(X(D), Y(w(D)), 5.5).setAttribute('style', `fill:var(--${c});stroke:var(--bg);stroke-width:2`);
      const t = n => S.find(s => s[0] === n)[3](D).toFixed(2);
      $('#wa-out').innerHTML = `<table class="grid"><tr><th>D = ${D.toFixed(1)}</th>${S.map(s => `<th><i class="key" style="background:var(--${s[1]})"></i> ${s[0]}</th>`).join('')}</tr><tr><th>Longest wait</th>${S.map(s => `<td>${D <= s[2] ? t(s[0]) : '–'}</td>`).join('')}</tr></table>`;
    };
    on(['wa-d'], draw);
    const move = e => { const p = new DOMPoint(e.clientX, e.clientY).matrixTransform(f.svg.getScreenCTM().inverse()); if (p.x > X(0) && p.x < X(6.1)) pick(clamp((p.x - X(0)) / 84, .2, 6)); };
    f.svg.addEventListener('pointermove', move); f.svg.addEventListener('pointerdown', move);
    const cap = document.createElement('figcaption'); cap.textContent = 'Sphere and circle end where D is half-way round.'; $('#f-wait').append(cap);
  },

  least() { // which observation the numbers are for
    on(['le-reads', 'le-last'], () => {
      const k = $('#le-last').checked ? 'last' : 'reads';
      for (const c of document.querySelectorAll('#least td[data-reads]')) c.textContent = c.dataset[k];
    });
  },

  closer() {
    const f = new Fig('#f-closer', 600, 620, 'Spacetime diagram of the ten-operation program');
    on(['cl-b', 'cl-c'], () => {
      const b = val('cl-b'), c = val('cl-c'), ok = c > b + 1e-9, X = x => 225 + x * 50; f.clear();
      const g = ok ? Math.min((c - b) / 4, .5) : .2, lo = ok ? 2 * b - 2 * c + 7 * g : 0, hi = 2 * b + 6 * g + .4, k = Math.min(48, 500 / (hi - lo + 1.2)), T = t => 560 - (t - lo + .4) * k;
      const xb = 225 - b * 28, xc = 225 + c * 42;
      for (const [x, n] of [[xb, 'B'], [225, 'me'], [xc, 'C']]) { f.line(x, 590, x, 40, 'th'); f.text(x, 28, n); }
      const lab = (x, t, s, cl, l) => { f.dot(x, T(t), 5.5, cl); f.text(x + (l ? -10 : 10), T(t) + 5, s, 'm halo', l ? 'end' : 'start'); };
      const p = [op('B', b + g, 'R', 'ping'), op('B', b + 2 * g, 'W', 'pong', 1), op('me', 0, 'W', 'ping', 1), op('me', 2 * b + 3 * g, 'R', 'pong')];
      f.line(225, T(0), xb, T(b), 'sig', 'sig'); f.line(xb, T(b + 2 * g), 225, T(2 * b + 2 * g), 'sig', 'sig');
      if (ok) {
        const u0 = 2 * b + 4 * g, w0 = u0 - c + g, u1 = w0 + g, w1 = u1 - c + g;
        p.push(op('me', w1, 'W', 'q', 1), op('me', u0, 'W', 'p', 0), op('me', u0 + 2 * g, 'R', 'p'), op('C', w0, 'W', 'p', 1), op('C', u1, 'W', 'q', 0), op('C', u1 + 2 * g, 'R', 'q'));
        f.line(xc, T(w0), 225, T(w0 + c), 'lg', 'long'); f.line(225, T(w1), xc, T(w1 + c), 'lg', 'long');
      }
      const at = {B: -b, me: 0, C: c, ping: 0, pong: -b, p: 0, q: c}, v = simulate(p, (i, j) => Math.abs(at[i] - at[j]));
      p.forEach((o, i) => lab(o.th === 'B' ? xb : o.th === 'C' ? xc : 225, o.t, o.k === 'W' ? `${o.loc} ← ${o.v}` : `${o.loc} → ${v[i]}`, o.k === 'W' ? 'w' : 'r', o.th === 'B'));
      const good = v.every(x => x === null || x === 1);
      $('#cl-out').innerHTML = ok ? `<span class="verdict">${good ? 'Possible' : 'Error'}.</span> Two trips to B take ${fmt(2 * b)}, two trips to C take ${fmt(2 * c)}. The schedule drawn here makes every read return 1.` : `<span class="verdict">Impossible.</span> Two trips to B take ${fmt(2 * b)} and do not fit inside two trips to C, ${fmt(2 * c)}. Only the exchange with B is drawn.`;
    });
    const cap = document.createElement('figcaption'); cap.textContent = 'Orange: the exchange with B. Purple: the two signals between me and C. The cells ping and p are stored with me, pong with B, q with C. Slopes differ because the two sides are drawn at different scales.'; $('#f-closer').append(cap);
  },

  ratios() {
    const f = new Fig('#f-ratios', 560, 520, 'Fractions closing in on a distance ratio');
    on(['ra-r'], () => {
      const r = val('ra-r'); f.clear(); let lo = [1, 1], hi = [1, 0]; const rows = [];
      while (rows.length < 9) { const m = [lo[0] + hi[0], lo[1] + hi[1]], yes = r > m[0] / m[1] + 1e-12; rows.push([m, yes]); if (yes) lo = m; else hi = m; if (m[1] > 40 || m[0] > 60) break; }
      f.text(60, 30, 'p/q', 's'); f.text(200, 30, 'C more than p/q times as far?', 's'); f.text(395, 30, 'operations', 's');
      rows.forEach(([[p, q], yes], i) => { const y = 62 + i * 30; f.text(60, y, `${p}/${q}`, 'm'); f.text(200, y, yes ? 'possible' : 'impossible', '').setAttribute('style', yes ? 'fill:var(--cell);font-weight:650' : 'fill:var(--soft)'); f.text(395, y, 4 * p + 6 * q, 'm'); });
      const L = lo[0] / lo[1], H = hi[1] ? hi[0] / hi[1] : 3.2, X = x => 40 + (x - 1) * 218, y = 400;
      f.line(40, y, 520, y, 'th'); for (const k of [1, 1.5, 2, 2.5, 3]) { f.line(X(k), y - 5, X(k), y + 5, 'th'); f.text(X(k), y + 26, k, 's'); }
      f.add('rect', {x: X(L), y: y - 24, width: Math.max(2, X(Math.min(H, 3.2)) - X(L)), height: 18, class: 'cell', style: 'opacity:.45'}); f.dot(X(r), y, 6, 'w');
      f.text(280, y - 42, `so far: between ${fmt(L, 3)} and ${hi[1] ? fmt(H, 3) : 'anything'}`, ''); f.text(280, y + 58, 'distance to C divided by distance to B', 's');
    });
  },

  moving() { // cells x at 0 and y at 10; both threads stand together at p in the first half and at q in the second
    const f = new Fig('#f-moving', 680, 540, 'Spacetime diagram: two threads near cell y, then near cell x');
    on(['mv-a', 'mv-b'], () => {
      const p = val('mv-a'), q = val('mv-b'), e = .1, T0 = 34, X = x => 190 + x * 30, T = t => 495 - t * 7.6; f.clear();
      const at = {A1: p, B1: p, A2: q, B2: q, x: 0, y: 10}, dl = (i, j) => Math.abs(at[i] - at[j]);
      const r1 = 2 * e + 2 * (10 - p), r2 = T0 + 2 * e + 2 * q; // each first read comes just after its news
      const ops = [op('A1', 0, 'W', 'x', 1), op('A1', e, 'W', 'y', 1), op('B1', r1, 'R', 'y'), op('B1', r1 + e, 'R', 'x'),
        op('A2', T0, 'W', 'y', 2), op('A2', T0 + e, 'W', 'x', 2), op('B2', r2, 'R', 'x'), op('B2', r2 + e, 'R', 'y')];
      const v = simulate(ops, dl), one = v[2] === 1 && v[3] === 0, two = v[6] === 2 && v[7] === 1;
      for (const [x, n] of [[0, 'cell x'], [10, 'cell y']]) { f.line(X(x), 515, X(x), 40, 'th').setAttribute('style', 'stroke:var(--cell)'); f.text(X(x), 28, n); }
      f.line(24, 515, 24, 60, 'ax'); f.text(24, 48, 'time', 's');
      f.poly([[X(p), 515], [X(p), T(23)], [X(q), T(T0 - 2)], [X(q), 40]], 'th').setAttribute('style', 'stroke-width:5;stroke-opacity:.75');
      const go2 = (a, t, cell, k) => { const d = Math.abs(a - cell); f.line(X(a), T(t), X(cell), T(t + d), k); f.line(X(cell), T(t + d), X(a), T(t + 2 * d), k); };
      go2(p, 0, 0, 'sig'); go2(p, e, 10, 'lg'); go2(q, T0, 10, 'lg'); go2(q, T0 + e, 0, 'sig');
      const lab = (a, t, s, k, up = 0) => { const y = T(t) - up, R = a > 5; f.line(X(a), T(t), X(R ? 10 : 0) + (R ? 10 : -10), y, 'ax'); f.dot(X(a), T(t), 7, k); f.text(X(R ? 10 : 0) + (R ? 14 : -14), y + 5, s, 'm halo', R ? 'start' : 'end'); };
      const gap = d => Math.max(0, 22 - d * 7.6); // keep a read's label clear of the write's
      lab(p, 0, 'x ← 1; y ← 1', 'w'); lab(p, r1, `y → ${v[2]}; x → ${v[3]}`, 'r', gap(r1)); lab(q, T0, 'y ← 2; x ← 2', 'w'); lab(q, r2, `x → ${v[6]}; y → ${v[7]}`, 'r', gap(r2 - T0));
      $('#mv-out').innerHTML = `<span class="verdict">First half ${one ? 'works' : 'fails'}, second half ${two ? 'works' : 'fails'}.</span> ` + (one && two ? 'The threads moved.' : p === q ? 'The threads did not move, so at least one half fails.' : 'The first needs the threads nearer to y, the second nearer to x.');
    });
    const cap = document.createElement('figcaption'); cap.textContent = 'Both threads stand together (thick line). Orange: news by way of x. Purple: news by way of y.'; $('#f-moving').append(cap);
  },

  three() { // A stays at 0. B moves right and passes A at time p; C moves left and passes A at time 0. Signal speed 1.
    const f = new Fig('#f-three', 480, 560, 'Spacetime diagram: signals from A round B and C, in both orders'), v = .3, w = .3;
    on(['th-p'], () => {
      const p = val('th-p'), s = Math.max(p, 0) + 1.2, U = 34, t0 = Math.min(p, 0) - .6, X = x => 240 + x * U, T = t => 535 - (t - t0) * U; f.clear();
      const B = [v, p], C = [-w, 0], end = 14.4 + t0;
      const trip = ([u, q], t) => { const a = Math.abs(u), m = (t - a * q) / (1 - a); return [m, u * (m - q), 2 * m - t]; }; // meets the part at time m, place x; back at A
      for (const [u, q, n] of [[0, 0, 'A'], [...B, 'B'], [...C, 'C']]) { f.line(X(u * (t0 - q)), T(t0), X(u * (end - q)), T(end), 'th'); f.text(X(u * (end - q)), T(end) - 10, n); }
      const go = (order, k, dx) => { let t = s; const pts = [[X(0) + dx, T(t)]]; for (const b of order) { const [m, x, r] = trip(b, t); pts.push([X(x) + dx, T(m)], [X(0) + dx, T(r)]); t = r; } f.poly(pts, k); return t; };
      const bc = go([B, C], 'sig', 0), cb = go([C, B], 'lg', p ? 0 : 3), d = cb - bc;
      f.dot(X(0), T(s), 6, 'tc'); f.text(X(0) + 12, T(s) + 18, 'start', 's halo', 'start');
      f.dot(X(0), T(bc), 6, 'w'); f.dot(X(0), T(cb), 6, 'tc').setAttribute('style', 'fill:var(--long)'); f.dot(X(0), T(p), 4, 'tc'); f.dot(X(0), T(0), 4, 'tc');
      $('#th-out').innerHTML = `<span class="verdict">${p > 0 ? 'C passed first' : p < 0 ? 'B passed first' : 'All three met at one moment'}.</span> ` + (Math.abs(d) < 1e-9 ? 'Equally long, and the same results as at rest.' : `The order ${d > 0 ? 'B, C' : 'C, B'} is back sooner, by ${fmt(Math.abs(d))}.`);
    });
    const c = document.createElement('figcaption'); c.textContent = 'Time runs upward. Orange: round B, then C. Purple: round C, then B.'; $('#f-three').append(c);
  },

  flashes() { // A at 0, B on the left, C on the right. A flash sent at s is back from B at P(s), from C at Q(s). One example for each row of the table.
    const f = new Fig('#f-flashes', 520, 560, 'A flash of A and its echoes from B and C'), a = .12, one = s => s + 1, wave = s => s + 1 + a * Math.sin(2 * Math.PI * s);
    const kinds = [{P: one, Q: s => s + 1 + a * Math.sin(Math.PI * s), cap: 'C moves in and out once in two units of time, a trip to B takes one.'}, {P: one, Q: wave, cap: 'C moves in and out once in one unit of time, exactly as long as a trip to B.'},
      {P: one, Q: s => s + 1 + a * (1 - Math.cos(2 * Math.PI * s)) / 2, cap: 'C moves out and back, and is never nearer than B. At whole times they are equally far.'}, {P: wave, Q: wave, cap: 'B and C move in and out together.'}];
    const n = document.createElement('figcaption'), radios = [...document.querySelectorAll('#fl-rows input')], U = 158, X = x => 165 + x * U, T = t => 545 - t * U, S = 385, top = 3.2;
    const draw = () => {
      const k = radios.findIndex(r => r.checked), {P, Q, cap} = kinds[k], s = val('fl-s'); f.clear();
      const path = (F, side) => { const pts = []; for (let u = -1; u < 4; u += .02) { const t = (u + F(u)) / 2; if (t >= 0 && t <= top) pts.push([X(side * (F(u) - u) / 2), T(t)]); } return pts; };
      for (const [F, side, name] of [[P, -1, 'B'], [Q, 1, 'C']]) { const pts = path(F, side); f.poly(pts, 'th'); f.text(pts.at(-1)[0], T(top) - 10, name); }
      f.line(X(0), T(0), X(0), T(top), 'th'); f.text(X(0), T(top) - 10, 'A'); f.line(S, T(0), S, T(top), 'th'); f.text(S, T(top) - 10, 'what A sees', 's');
      const route = (word, cls, dx) => { let t = s; const pts = [[X(0) + dx, T(t)]]; for (const c of word) { const F = c === 'B' ? P : Q, r = F(t); pts.push([X((c === 'B' ? -1 : 1) * (r - t) / 2) + dx, T((t + r) / 2)], [X(0) + dx, T(r)]); t = r; } f.poly(pts, cls); return t; };
      const words = k ? ['B', 'C'] : ['BC', 'CB'], b = route(words[0], 'sig', k ? 0 : -2), c = route(words[1], 'lg', k ? 0 : 2), tie = Math.abs(b - c) < 1e-9;
      f.dot(X(0), T(s), 6); f.dot(S, T(s), 6); f.text(S + 14, T(s) + 5, 'flash', 'halo', 'start');
      [[b, 'var(--sig)', k ? 'from B' : 'B, then C', -1], [c, 'var(--long)', k ? 'from C' : 'C, then B', 1]].forEach(([t, col, name, side]) => {
        for (const x of [X(0), S]) f.dot(x, T(t), 6).setAttribute('style', `fill:${col}`); f.text(S + side * 14, T(t) + 5, name, 'halo', side < 0 ? 'end' : 'start'); });
      const first = b < c ? 'B' : 'C', v = x => `<span class="verdict">${x}</span> `;
      $('#fl-out').innerHTML = k === 0 ? (tie ? v('Both orders return together.') + 'At other moments they do not.' : v(`${first} first, then ${first === 'B' ? 'C' : 'B'}, is back sooner.`) + 'At rest the two would tie.')
        : k === 1 ? (tie ? v('B and C answer together.') : v(`${first} answers first.`) + `At rest this says that ${first} is nearer.`) + (tie ? ' Move the slider either way.' : ` Half a unit ${s < .5 ? 'later' : 'earlier'} it is the opposite.`)
        : k === 2 ? v(tie ? 'B and C answer together.' : 'B answers first.') + 'C is never first, so it seems farther. But its extra delay, added up any number of times, never makes one trip to B.'
        : v('B and C answer together.') + 'So it is at every moment, as if nothing moved.';
      n.textContent = 'Time runs upward. ' + cap;
    };
    radios.forEach(r => r.addEventListener('change', () => { draw(); fit(); })); on(['fl-s'], draw); $('#f-flashes').append(n);
  },

  bounce() { // left: A at rest at 0, B at x = sqrt(1 + t^2). Right: two galaxies in conformal time, which lasts 62.8
    const f = new Fig('#f-bounce', 670, 500, 'Signals bouncing between A and an accelerating B, and between two galaxies');
    on(['bn-d'], () => {
      const U = 66, X = x => 98 + x * U, T = t => 330 - t * U, lo = -2, hi = 4; f.clear();
      const bx = t => Math.sqrt(1 + t * t), hit = s => (s * s - 1) / (2 * s); // a signal from A at s < 0 meets B at hit(s)
      const pts = []; for (let t = lo; t < 3.55; t += .05) pts.push([X(bx(t)), T(t)]);
      f.text(200, 24, 'B accelerates for ever'); f.line(X(0), T(lo), X(0), T(hi), 'th'); f.poly(pts, 'th'); f.text(X(0), T(hi) - 8, 'A', 's'); f.text(X(bx(lo)) + 4, T(lo) + 20, 'B', 's');
      f.line(X(0), T(0), X(3.7), T(3.7), 'rd'); f.dot(X(0), T(0), 4, 'tc'); f.text(X(0) - 10, T(0) - 10, 'too late', 's', 'end'); f.text(X(0) - 10, T(0) + 22, 'in time', 's', 'end');
      const s = -.6, m = hit(s), r = m + bx(m);
      f.line(X(0), T(s), X(bx(m)), T(m), 'sig'); f.line(X(bx(m)), T(m), X(0), T(r), 'sig'); f.line(X(0), T(r), X(hi - r), T(hi), 'lg').setAttribute('style', 'stroke-dasharray:5 5');
      f.text(X(.5), T(s + .5) + 24, '1', 'halo'); f.text(X(.8), T(m + bx(m) - .8) - 8, '2', 'halo'); f.text(X(hi - r) + 6, T(hi) + 6, 'never arrives', 's halo', 'start');
      const L = 62.8, d = val('bn-d'), n = Math.ceil(L / d) - 1, V = 6.1, G = x => 410 + x * V, C = t => 462 - t * V;
      f.text(535, 24, 'two galaxies'); for (const y of [0, 46.1, L]) f.line(400, C(y), 662, C(y), 'ax');
      f.text(664, C(0) + 18, 'beginning', 's', 'end'); f.text(664, C(L) - 7, 'end of time', 's', 'end'); f.text(664, C(46.1) - 5, 'now', 's', 'end');
      f.line(G(0), C(0), G(0), C(L), 'th'); f.line(G(d), C(0), G(d), C(L), 'th');
      for (let k = 0; k <= n; k++) { const t = k * d, e = Math.min(L, t + d), a = k % 2 ? d : 0, b = a + (k % 2 ? -1 : 1) * (e - t);
        const l = f.line(G(a), C(t), G(b), C(e), k < n ? 'sig' : 'lg'); if (k === n) l.setAttribute('style', 'stroke-dasharray:5 5'); }
      $('#bn-out').innerHTML = `<span class="verdict">${d} billion light years apart today: ${n} trip${n > 1 ? 's' : ''} in all of time.</span>` + (n < 2 ? ' No message is ever answered.' : '');
    });
    const c = document.createElement('figcaption'); c.textContent = 'Dashed: signals that never arrive, and B’s horizon. On the right, time is stretched so that the galaxies stand still, and light covers 63 billion light years in all.'; $('#f-bounce').append(c);
  },

  window() { // B at x = sqrt(1 + t^2), C its mirror image. A signal of A sent at t < 0 is answered at -1/t. In the clock tau every trip takes 1.
    const f = new Fig('#f-window', 670, 500, 'Left: A between two accelerating parts. Right: three parts at rest, each watched for a while');
    const tau = t => t < 0 ? 2 / (1 - t) : 2 + 2 * t / (1 + t), R = t => -1 / t;
    for (const t of [-3, -1, -.4]) if (Math.abs(tau(R(t)) - tau(t) - 2) > 1e-9) throw Error('window');
    on(['wn-t'], () => {
      const s = val('wn-t'), ok = s < -1e-9, U = 42, X = x => 165 + x * U, T = t => 285 - t * U, lo = -3.2, hi = 5, dash = l => l.setAttribute('style', 'stroke-dasharray:5 5'); f.clear();
      const bx = t => Math.sqrt(1 + t * t), xm = 3.6;
      f.text(X(0), 24, 'accelerating for ever'); f.text(520, 24, 'at rest, watched for a while');
      f.line(X(0), T(lo), X(0), T(hi), 'th'); f.text(X(0), T(lo) + 20, 'A', 's');
      for (const k of [1, -1]) { const pts = []; for (let t = lo; t < 3.45; t += .05) pts.push([X(k * bx(t)), T(t)]); f.poly(pts, 'th'); f.text(X(k * bx(lo)), T(lo) + 20, k > 0 ? 'B' : 'C', 's'); f.line(X(0), T(0), X(k * xm), T(xm), 'rd'); }
      f.dot(X(0), T(0), 4, 'tc');
      const m = ok ? (s * s - 1) / (2 * s) : 0, back = ok ? R(s) : 0;
      for (const k of [1, -1]) if (ok) { // outside the drawing the rays are cut at its edge
        const far = Math.min(m, 3.45); f.line(X(0), T(s), X(k * (far - s)), T(far), 'sig');
        if (m < 3.45) { const e = Math.min(back, hi); f.line(X(k * bx(m)), T(m), X(k * (back - e)), T(e), 'sig'); }
      } else dash(f.line(X(0), T(s), X(k * xm), T(s + xm), 'lg'));
      f.dot(X(0), T(s), 6, 'w');
      const V = 80, G = x => 520 + x * 95, C = t => 455 - t * V;
      for (const [x, a, b, n] of [[0, 0, 4, 'A'], [1, 1, 3, 'B'], [-1, 1, 3, 'C']]) { f.line(G(x), C(-.15), G(x), C(5), 'ax'); f.line(G(x), C(a), G(x), C(b), 'th').setAttribute('style', 'stroke-width:5'); f.text(G(x), C(-.15) + 18, n, 's'); }
      const c = tau(s);
      for (const k of [1, -1]) { const l = f.line(G(0), C(c), G(k), C(c + 1), ok ? 'sig' : 'lg'); if (ok) f.line(G(k), C(c + 1), G(0), C(c + 2), 'sig'); else dash(l); }
      f.dot(G(0), C(c), 6, 'w');
      $('#wn-out').innerHTML = `<span class="verdict">${ok ? 'In time.' : 'Too late.'}</span> ` + (ok ? 'B and C get the signal and A gets both answers, in both worlds.' : 'On the left it never arrives. On the right it arrives after B and C are no longer watched.');
    });
    const n = document.createElement('figcaption'); n.textContent = 'The same signals in both. Time runs upward, and the clocks on the right are chosen so that every trip takes equally long. Blue: the limit. Only signals sent before it catch B and C.'; $('#f-window').append(n);
  },

  echoes() { // A at 0. B passes A at time 0 and recedes to the left at 1/5, C passes at time 1 and recedes to the right at 1/3
    const f = new Fig('#f-echoes', 640, 560, 'A flash of A and its four echoes, from B, from C, and round the loop both ways'), vb = .2, vc = 1 / 3;
    const back = {B: t => t * (1 + vb) / (1 - vb), C: t => 1 + (t - 1) * (1 + vc) / (1 - vc)}, place = {B: t => -vb * t, C: t => vc * (t - 1)};
    const E = [['from B', 'B', 'var(--sig)', -1], ['from C', 'C', 'var(--rd)', 1], ['round B, then C', 'BC', 'var(--long)', -1], ['round C, then B', 'CB', 'var(--cell)', 1]];
    on(['ec-s'], () => {
      const s = val('ec-s'), U = 61, X = x => 150 + x * U, T = t => 530 - t * U, S = 470; f.clear();
      f.line(X(0), T(0), X(0), T(8.2), 'th'); f.text(X(0), T(8.2) - 9, 'A', 's');
      f.line(X(0), T(0), X(place.B(8.2)), T(8.2), 'th'); f.text(X(place.B(8.2)), T(8.2) - 9, 'B', 's');
      f.line(X(-1 / 3), T(0), X(place.C(8.2)), T(8.2), 'th'); f.text(X(place.C(8.2)), T(8.2) - 9, 'C', 's');
      f.line(S, T(0), S, T(8.2), 'th'); f.text(S, T(8.2) - 9, 'what A sees', 's');
      const seen = E.map(([name, route, col, side], i) => { let t = s; const pts = [[X(0), T(t)]];
        for (const b of route) { const r = back[b](t), m = (t + r) / 2; pts.push([X(place[b](m)), T(m)], [X(0), T(r)]); t = r; }
        f.poly(pts.map(([x, y]) => [x + (route[1] ? i - 1.5 : 0) * 3, y]), 'sig').setAttribute('style', `stroke:${col}`);
        f.dot(X(0), T(t), 5, 'tc').setAttribute('style', `fill:${col}`); f.dot(S, T(t), 6, 'tc').setAttribute('style', `fill:${col}`);
        f.text(S + side * 14, T(t) + 5, name, 'halo', side < 0 ? 'end' : 'start'); return [t, name]; });
      f.dot(X(0), T(s), 6, 'tc'); f.dot(S, T(s), 6, 'tc'); f.text(S - 14, T(s) + 5, 'flash', 'halo', 'end');
      const d = seen[0][0] - seen[1][0];
      $('#ec-out').innerHTML = `<span class="verdict">${Math.abs(d) < 1e-9 ? 'B’s and C’s answers return together.' : d < 0 ? 'B answers first.' : 'C answers first.'}</span> ${Math.abs(d) < 1e-9 ? '' : `The order changes if A sends ${d > 0 ? 'later' : 'earlier'}.`}`;
    });
    const n = document.createElement('figcaption'); n.textContent = 'Time runs upward. B passed A first and moves left. C passed later, is faster and moves right.'; $('#f-echoes').append(n);
  },

  speed() { // A at 0, B at rest at -1/2, C at x = vt. The flash leaves at time 1
    const f = new Fig('#f-speed', 520, 560, 'A at rest beside B, C moving away, and two relays of one flash');
    on(['sp-v'], () => {
      const v = val('sp-v'), K = (1 + v) / (1 - v), U = 71, X = x => 130 + x * U, T = t => 535 - t * U, end = 7.15, s = 1; f.clear();
      f.line(X(0), T(0), X(0), T(end), 'th'); f.line(X(-.5), T(0), X(-.5), T(end), 'th'); f.line(X(0), T(0), X(v * end), T(end), 'th');
      f.text(X(0), T(end) - 9, 'A', 's'); f.text(X(-.5), T(end) - 9, 'B', 's'); f.text(X(v * end), T(end) - 9, 'C', 's');
      const go = (route, k, dx) => { let t = s; const pts = [[X(0) + dx, T(t)]]; for (const b of route) { const r = b === 'C' ? K * t : t + 1, m = (t + r) / 2; pts.push([X(b === 'C' ? v * m : -.5) + dx, T(m)], [X(0) + dx, T(r)]); t = r; } f.poly(pts, k); return t; };
      const one = go('CBB', 'sig', 0), two = go('BC', 'lg', 0), d = two - one;
      f.dot(X(0), T(s), 6, 'tc'); f.text(X(-.5) - 10, T(s) + 5, 'flash', 's halo', 'end');
      f.dot(X(0), T(one), 6, 'w'); f.dot(X(0), T(two), 6, 'tc').setAttribute('style', 'fill:var(--long)');
      $('#sp-out').innerHTML = `<span class="verdict">${fmt(v, 2)} of the signal speed: ${d > 1e-9 ? 'possible' : 'impossible'}.</span> ` + (d > 0 ? `C, B, B is home sooner, by ${fmt(d, 2)} ticks.` : `B, C is home sooner, by ${fmt(-d, 2)} ticks.`);
    });
    const n = document.createElement('figcaption'); n.textContent = 'Time runs upward. Orange: to C, then twice to B. Purple: to B, then to C.'; $('#f-speed').append(n);
  },

  events() { // body k goes from corner k of a triangle to the point opposite corner k+1, in time 3/2; signals start at time 0
    const f = new Fig('#f-events', 560, 540, 'Three bodies circulating in a plane, with the signals they sent at the start');
    const col = ['var(--sig)', 'var(--rd)', 'var(--long)'], c = k => { const a = Math.PI / 2 + k * 2 * Math.PI / 3; return [Math.cos(a), Math.sin(a)]; };
    const A = [0, 1, 2].map(c), B = [0, 1, 2].map(k => c(k + 1).map(v => -v)), d = (p, q) => Math.hypot(p[0] - q[0], p[1] - q[1]);
    on(['ev-t'], () => {
      const t = val('ev-t'), U = 102, X = p => [280 + p[0] * U, 270 - p[1] * U], P = A.map((a, k) => a.map((v, i) => v + (B[k][i] - v) * t / 1.5)); f.clear();
      A.forEach((a, k) => { const [x, y] = X(a); if (t) f.add('circle', {cx: x, cy: y, r: t * U}).setAttribute('style', `fill:${col[k]};fill-opacity:.07;stroke:${col[k]};stroke-width:2`); });
      A.forEach((a, k) => { const [x, y] = X(a), [u, v] = X(P[k]); f.line(x, y, ...X(B[k]), 'ax'); f.line(x, y, u, v, 'th').setAttribute('style', `stroke:${col[k]};stroke-width:3`);
        f.dot(x, y, 4, 'tc').setAttribute('style', `fill:${col[k]}`); f.dot(u, v, 11, 'tc').setAttribute('style', `fill:${col[k]}`);
        const L = Math.hypot(...P[k]) || 1; f.text(u + P[k][0] / L * 26, v - P[k][1] / L * 26 + 5, k + 1, 'halo'); });
      const heard = [0, 1, 2].map(k => [0, 1, 2].filter(j => j !== k && d(A[j], P[k]) < t));
      if (t === 1.5 && heard.some((l, k) => l.length !== 1 || l[0] !== (k + 2) % 3)) throw Error('events');
      $('#ev-out').innerHTML = heard.map((l, k) => `<b>${k + 1}</b> has heard from ${l.length ? l.map(i => i + 1).join(' and ') : 'nobody'}`).join('. ') + '.';
    });
    const n = document.createElement('figcaption'); n.textContent = 'Seen from above. Each thread sends news when it starts. At the end each has heard from exactly one of the other two.'; $('#f-events').append(n);
  },

  common() { // time runs upwards; signals climb 90 units on their way
    const f = new Fig('#f-common', 560, 450, 'Left: B hears the first event of A before the second. Right: B hears of a finished task only.');
    const B = (x, marks) => { let y = 420; for (const [to, c, t] of marks) { f.line(x, y, x, to, 'th').setAttribute('style', `stroke:var(--${c});stroke-width:${c === 'sig' ? 6 : 3}`); f.text(x + 14, (y + to) / 2 + 5, t, c === 'sig' ? '' : 's', 'start'); y = to; } };
    for (const [x, t] of [[20, 'In a space'], [320, 'Fork and join']]) { f.text(x, 24, t, '', 'start'); f.text(x + 30, 446, 'A', 's'); f.text(x + 125, 446, 'B', 's'); }
    f.line(50, 420, 50, 50, 'th'); f.line(50, 350, 141, 262, 'sig', 'sig'); f.line(50, 240, 141, 152, 'sig', 'sig'); f.dot(50, 350, 7); f.dot(50, 240, 7); f.text(38, 355, '1', '', 'end'); f.text(38, 245, '2', '', 'end');
    B(145, [[260, 'soft', 'nothing yet'], [150, 'sig', 'only the first'], [50, 'ink', 'both']]);
    f.line(350, 420, 350, 50, 'th'); f.add('rect', {x: 324, y: 215, width: 52, height: 160, rx: 8, class: 'ax'}).setAttribute('style', 'fill:var(--card);stroke:var(--ink)'); f.line(350, 375, 350, 215, 'th'); f.line(376, 215, 441, 152, 'sig', 'sig'); f.dot(350, 350, 7); f.dot(350, 240, 7); f.text(338, 355, '1', '', 'end'); f.text(338, 245, '2', '', 'end');
    B(445, [[150, 'soft', 'nothing yet'], [50, 'ink', 'both']]);
    const n = document.createElement('figcaption'); n.textContent = 'Time runs upwards. A does two things, and B hears of them. On the right they form one task, and B hears of it when it has finished.'; $('#f-common').append(n);
  },

  flat() { // the second experiment is turned, scaled and moved until its two marked places are those of the first
    const f = new Fig('#f-flat', 560, 470, 'Above, two experiments that come to share two places. Below, the middle between two places, and four places equally far apart.');
    const P = [[120, 175], [205, 100], [80, 70], [215, 200], [150, 40]], Q = [[390, 80], [430, 105], [395, 135], [455, 65], [470, 130]];
    const mul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], sub = (a, b) => [a[0] - b[0], a[1] - b[1]];
    const u = sub(P[1], P[0]), v = sub(Q[1], Q[0]), k = Math.hypot(...u) / Math.hypot(...v), th = Math.atan2(u[1], u[0]) - Math.atan2(v[1], v[0]);
    const mid = (a, b) => [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2], cp = mid(P[0], P[1]), cq = mid(Q[0], Q[1]);
    on(['fl-t'], () => {
      const t = val('fl-t'), m = k ** t, z = [m * Math.cos(th * t), m * Math.sin(th * t)], c = [cq[0] + (cp[0] - cq[0]) * t, cq[1] + (cp[1] - cq[1]) * t]; f.clear();
      const X = Q.map(q => { const w = mul(sub(q, cq), z); return [c[0] + w[0], c[1] + w[1]]; });
      if (t === 1 && [0, 1].some(i => Math.hypot(...sub(X[i], P[i])) > 1e-6)) throw Error('flat');
      for (const [A, cl] of [[P, 'sig'], [X, 'lg']]) { for (const i of [2, 3, 4]) for (const j of [0, 1]) f.line(...A[j], ...A[i], cl).setAttribute('style', 'stroke-width:1.6;opacity:.75'); f.line(...A[0], ...A[1], 'th'); }
      for (const [A, cl] of [[P, 'sig'], [X, 'long']]) A.forEach((a, i) => { const e = f.dot(...a, i < 2 ? 8 : 6); if (i > 1) e.setAttribute('style', `fill:var(--${cl});stroke:none`); });
      f.text(148, 238, 'one experiment', 's'); if (t < .5) f.text(430, 238, 'another', 's'); else if (t > .97) f.text(148, 256, 'and another at the same two places', 's');
      const y = 375, L = 36, R = 244, C = 140; f.line(L, y, R, y, 'ax');
      f.path(`M${L} ${y - 10}Q${C} ${y - 85} ${R} ${y - 10}`, 'sig'); f.path(`M${R} ${y - 10}Q${C} ${y - 55} ${L} ${y - 10}`, 'sig', 'sig');
      for (const s of [0, 1]) f.path(`M${L} ${y + 10 + s * 7}Q${(L + C) / 2} ${y + 34 + s * 22} ${C - 3} ${y + 10 + s * 7}Q${(L + C) / 2} ${y + 22 + s * 22} ${L + 2} ${y + 11 + s * 7}`, 'lg');
      f.dot(L, y, 8); f.dot(R, y, 8); f.dot(C, y, 7).setAttribute('style', 'fill:var(--long);stroke:none'); f.text(L - 14, y + 5, 'A', '', 'end'); f.text(R + 14, y + 5, 'B', '', 'start'); f.text(C, 456, 'half way', 's');
      const T = [[430, 300], [355, 405], [500, 415], [455, 365]]; for (let i = 0; i < 4; i++) for (let j = 0; j < i; j++) f.line(...T[i], ...T[j], 'th').setAttribute('style', i === 3 ? 'stroke-width:1.5;stroke-dasharray:5 5' : '');
      T.forEach(p => f.dot(...p, 8)); f.text(430, 456, 'four, all equally far apart', 's');
    });
  },

  still() { // people from one event; below, a triangle in the space of their velocities (Klein to Poincare disc)
    const f = new Fig('#f-still', 560, 490, 'Above, the paths of five people, parallel or flying apart from one event. Below, the triangle of quickest signals between three people of such a family.');
    on(['wh-v'], () => {
      const s = val('wh-v'), C = 280, now = 75, low = 250, X = [-130, -65, 0, 65, 130], T = s ? 130 / s : 1e9, bot = -Math.min(low - now, T), pos = (x, t) => C + x * (1 + t / T); f.clear();
      f.line(60, now, 500, now, 'ax'); f.text(508, now + 5, 'now', 's', 'start');
      for (const x of X) f.line(pos(x, bot), now - bot, pos(x, 55), now - 55, 'th');
      const v = s / 2; let t = Math.max(bot, -T + 14);                  // echoes between the middle and its neighbour
      for (;;) { const d = (65 + v * t) / (1 - v), a = t + d, b = a + d; if (a > 55) break;
        f.line(C, now - t, C + d, now - a, 'sig', 'sig'); if (b > 55) break; f.line(C + d, now - a, C, now - b, 'sig', 'sig'); t = b; }
      for (const x of X) f.dot(pos(x, 0), now, 7);
      if (T < low - now) { f.dot(C, now + T, 5); f.text(C + 16, now + T + 6, 'all in one place', 's', 'start'); }
      const c = [C, 395], R = 95, k = [0, 1, 2].map(i => [Math.sin(2 * Math.PI * i / 3) * s, -Math.cos(2 * Math.PI * i / 3) * s]);
      const disc = p => { const w = 1 + Math.sqrt(1 - p[0] ** 2 - p[1] ** 2); return [p[0] / w, p[1] / w]; }, m = s ? R / Math.hypot(...disc(k[0])) : 1;
      const V = [0, 1, 2].map(i => [c[0] + R * Math.sin(2 * Math.PI * i / 3), c[1] - R * Math.cos(2 * Math.PI * i / 3)]);
      f.poly(V, 'ax', true);
      for (let i = 0; i < 3; i++) { const j = (i + 1) % 3; f.poly(s ? [...Array(25)].map((_, n) => { const q = disc([0, 1].map(z => k[i][z] + (k[j][z] - k[i][z]) * n / 24)); return [c[0] + m * q[0], c[1] + m * q[1]]; }) : [V[i], V[j]], 'sig'); }
      V.forEach(p => f.dot(...p, 8));
      const ang = 2 * Math.atan(Math.sqrt(1 - s * s) / Math.sqrt(3)) * 180 / Math.PI;
      f.text(400, 380, 'each angle ' + fmt(ang, 0) + '°', '', 'start'); f.text(400, 402, 'together ' + fmt(3 * ang, 0) + '°', 's', 'start');
      f.text(C, 482, 'the triangle that three of them find', 's');
    });
  },

  tides() { // four lamps on a circle, four listeners on its axis; the fourth hears the fourth lamp early or late
    const f = new Fig('#f-tides', 560, 480, 'Four lamps on a circle, four listeners on its axis, and for each listener a line of time with the four arrivals.');
    const C = 175, Y = 330, lamp = [[45, 345], [205, 382], [300, 318], [140, 283]], ear = [[C, 60], [C, 135], [C, 210], [C, 440]];
    on(['ti-s'], () => {
      const s = val('ti-s'), late = -34 * s; f.clear();
      f.line(C, 30, C, 465, 'ax'); const o = f.path(`M${C - 135} ${Y}A135 55 0 1 0 ${C + 135} ${Y}A135 55 0 1 0 ${C - 135} ${Y}`, 'ax'); o.setAttribute('style', 'fill:none');
      ear.forEach((e, i) => lamp.forEach((l, j) => { const last = i === 0 && j === 2; f.line(...l, ...e, last ? 'lg' : 'sig').setAttribute('style', i ? 'stroke-width:1;opacity:.35' : last ? 'stroke-width:2.6' : 'stroke-width:1.6'); }));
      lamp.forEach((l, j) => { const d = f.dot(...l, 8); d.setAttribute('style', `fill:var(--${j === 2 ? 'long' : 'sig'});stroke:none`); });
      ear.forEach((e, i) => { f.dot(...e, 8); const y = e[1], T = 460; f.line(385, y, 535, y, 'ax');
        for (let j = 0; j < 4; j++) { const x = T + (i === 0 && j === 2 ? late : 0), y2 = y - 22 + 11 * j; f.line(x, y2 - 5, x, y2 + 5, j === 2 ? 'lg' : 'sig').setAttribute('style', 'stroke-width:4'); }
        f.text(385, y - 9, ['fourth', 'third', 'second', 'first'][i], 's', 'start'); });
      f.text(460, 28, 'what each one hears', 's'); f.text(535, 460, 'time →', 's', 'end');
    });
    const c = document.createElement('figcaption'); c.textContent = 'The effect is exaggerated. The first three listeners and the lamps are placed so that each of the three hears all flashes together.'; $('#f-tides').append(c);
  },

  copies() { // time runs upwards; p on the left, z on the right; between the two light cones of z nothing at p is related to z
    const f = new Fig('#f-copies', 560, 490, 'A row of equal experiments at one place, all in the time that is unrelated to one event z.');
    const X = 215, Z = 415, Y = 235, D = 200, dots = [[0, -.62], [-.3, -.1], [.32, -.18], [-.12, .3], [.1, .66]], rel = [[0, 1], [0, 2], [1, 3], [2, 4], [3, 4]];
    on(['co-k'], () => {
      const k = val('co-k'), h = D / k; f.clear();
      f.poly([[X, Y - D], [Z, Y], [X, Y + D], [X - D, Y]], 'ax', true).setAttribute('style', 'fill:var(--soft);fill-opacity:.09;stroke:none');
      f.line(X, 20, X, 470, 'ax'); f.line(Z, 20, Z, 470, 'ax');
      f.line(Z, Y, X, Y - D, 'sig', 'sig'); f.line(X, Y + D, Z, Y, 'sig', 'sig');
      for (let i = 0; i < k; i++) { const c = Y + D - h * (2 * i + 1), g = h * .96;
        f.poly([[X, c - g], [X + g, c], [X, c + g], [X - g, c]], 'ax', true).setAttribute('style', 'fill:var(--long);fill-opacity:.12;stroke:var(--long);stroke-width:1.5');
        const P = dots.map(([a, b]) => [X + a * g, c - b * g]); for (const [a, b] of rel) f.line(...P[a], ...P[b], 'lg').setAttribute('style', `stroke-width:${Math.max(.7, 2 - k / 9)}`);
        P.forEach(p => f.dot(...p, Math.max(1.6, 6 - k / 3)).setAttribute('style', 'fill:var(--long);stroke:none')); }
      f.dot(Z, Y, 8); f.text(Z + 18, Y + 6, 'z', '', 'start'); f.text(Z - 8, Y - D + 30, 'has heard of z', 's', 'end'); f.text(Z - 8, Y + D - 20, 'known at z', 's', 'end');
      f.line(X - 185, Y - D, X - 185, Y + D, 'th'); for (const y of [Y - D, Y + D]) f.line(X - 191, y, X - 179, y, 'th'); f.text(X - 172, Y - D + 14, '2D', '', 'start');
    });
    const c = document.createElement('figcaption'); c.textContent = 'Time runs upwards. The copies are at one place, and z is as far away as possible. More copies must be smaller.'; $('#f-copies').append(c);
  },

  oneclock() {
    const f = new Fig('#f-oneclock', 480, 424, 'A clock probes two events. Sending and return times for B lie strictly inside the times for A.');
    const caption = $('#oc-result'), X = x => 240 + 22*x, T = t => 388 - 22*t;
    $('#f-oneclock').append(caption);
    on(['oc-fine'], () => {
      const n = 2**val('oc-fine'), outer = 5.4, inner = 4.2;
      const ticks = Array.from({length:n-1}, (_,j) => 16*(j+1)/n);
      const inside = t => inner < Math.abs(t-8) && Math.abs(t-8) < outer;
      const count = ticks.filter(t => t < 8 && inside(t)).length;
      f.clear();
      f.text(240,26,'Clock');
      f.line(X(0),T(0),X(0),T(16),'th');
      f.text(240,414,n+' equal intervals','s');
      for (const sign of [-1,1]) {
        const lo = 8+sign*(sign>0?inner:outer), hi = 16/n;
        f.add('rect',{x:154,y:T(lo+outer-inner),width:172,height:22*(outer-inner),rx:4,class:'shade'});
        f.text(335,T(lo+(outer-inner)/2)+5,sign>0?'Hear B alone':'Reach B alone','s','start');
        for (const t of ticks) {
          if (Math.sign(t-8)!==sign || !inside(t)) continue;
          f.dot(X(0),T(t),Math.min(4.5,hi*9),'w');
        }
      }
      for (const t of ticks) if (!inside(t)) f.line(235,T(t),245,T(t),'th');
      for (const [x,label,stroke,color] of [[outer,'A','sig','w'],[-inner,'B','rd','r']]) {
        const a = 8-Math.abs(x), b = 8+Math.abs(x);
        f.line(X(0),T(a),X(x),T(8),stroke, color==='w'?'sig':'rd');
        f.line(X(x),T(8),X(0),T(b),stroke, color==='w'?'sig':'rd');
        f.dot(X(x),T(8),6,color);
        f.text(X(x)+(x<0?-19:19),T(8)+5,label,color);
        for (const t of [a,b]) {
          f.line(152,T(t),229,T(t),stroke);
          f.text(143,T(t)+5,label+'  '+fmt(t),color,'end');
        }
      }
      caption.textContent = 'Time runs upwards. '+(count===0 ? 'No tick falls in either shaded gap. Try finer ticks.' :
        count===1 ? 'One tick in each gap distinguishes A from B in both directions.' :
        count+' ticks fall in each gap. Two leave slack in both comparisons, even in a limit.');
    });
  },

  fourticks() {
    const f = new Fig('#f-fourticks', 500, 380, 'The same four ticks on two time dials. Align the first three marks. The fourth depends on radius.');
    const caption = $('#ft-result'), X = value => 135+71*value;
    $('#f-fourticks').append(caption);
    on(['ft-radius'], () => {
      const r = val('ft-radius'), radii = [1, r];
      f.clear();
      for (const x of [-1,0,1]) {
        f.line(X(x),233,X(x),324);
        f.text(X(x),354,String(x),'s');
      }
      f.text(250,206,'With A, B and C lined up');
      const places = radii.map((radius, j) => {
        const cx = 126+248*j, cy = 99, y = 244+68*j;
        const stroke = j ? 'rd' : 'sig', color = j ? 'r' : 'w';
        f.dot(cx,cy,66,'ax');
        f.text(cx,cy+8,'R = '+fmt(radius,2),color);
        f.line(28,y,467,y,stroke);
        let last;
        for (let i = 0; i < 4; ++i) {
          const theta = (i-1.5)/radius, label = 'ABCD'[i];
          const point = k => [cx+k*Math.sin(theta),cy-k*Math.cos(theta)];
          const [x1,y1] = point(85);
          if (i) f.path('M'+last.join(' ')+' A66 66 0 0 1 '+point(66).join(' '),stroke);
          last = point(66);
          f.dot(...last,5,color);
          f.text(x1,y1+6,label,color);
          const pos = Math.tan((i-1)/(2*radius))/Math.tan(1/(2*radius));
          f.dot(X(pos),y,5,color);
          f.text(X(pos),y+(j?25:-12),label,color);
          if (i===3) {
            f.text(X(pos)+12,y+(j?25:-12),fmt(pos,3),color,'start');
            return pos;
          }
        }
      });
      f.line(X(places[0]),251,X(places[1]),305,'lg');
      caption.textContent = r===1 ? 'The radii are equal. All four marks agree.' :
        'The fourth marks differ by '+fmt(Math.abs(places[0]-places[1]),3)+' on this scale. Move the slider until they agree.';
    });
  },

  tickcost() {
    const f = new Fig('#f-tickcost',500,369,'The exact midpoint is impossible. Narrow bands around the division points for one more piece allow nearby cuts.');
    const caption = $('#cost-result'), X = x => 35 + 430*x;
    $('#f-tickcost').append(caption);
    on(['cost-b'], () => {
      const b = val('cost-b'), n = 2**b, N = n+1, eps = 1/(3*n*N);
      f.clear();
      $('#cost-ask').textContent = 'To narrow the radius to a range of 1/'+n+' of a light second takes exactly '+(b+1)+' yes-or-no questions in the worst case. Choose each program after hearing the earlier answers.';
      f.text(250,30,n+' exact pieces');
      f.text(250,179,N+' pieces, one cut in each blue band','r');
      for (const [m,y] of [[n,77],[N,230]]) {
        f.line(X(0),y,X(1),y,'th');
        for (const x of [0,1]) {
          f.line(X(x),y-15,X(x),y+15,'th');
          f.text(X(x),y+40,String(x+1));
        }
        for (let j=1; j<m; ++j) {
          const x = X(j/m);
          if (m===n) f.line(x,y-15,x,y+15,j===m/2?'sig':'th');
          else f.add('rect',{x:X(j/m-eps),y:y-18,width:860*eps,height:36,style:'fill:var(--rd);fill-opacity:.7'});
        }
      }
      f.text(250,117,'1.5 must be an endpoint','w');
      const k = Math.floor(N/2)/N;
      f.line(X(k-eps),251,114,309);
      f.line(X(k+eps),251,386,309);
      f.add('rect',{x:114,y:309,width:272,height:11,style:'fill:var(--rd);fill-opacity:.7'});
      f.text(114,346,fmt(1+k-eps,4),'r');
      f.text(386,346,fmt(1+k+eps,4),'r');
      caption.textContent = 'Radius in light seconds. Even the widest possible piece in the lower drawing is shorter than 1/'+n+'. The blue bands show where to look for tests.';
    });
  },

  changing() {
    const f = new Fig('#f-changing', 520, 405, 'The circle radius and a measure of Weyl curvature for the two histories. B approaches A as the wait grows.');
    const caption = document.createElement('figcaption');
    caption.setAttribute('aria-live', 'polite');
    $('#f-changing').append(caption);
    // CHANGING.md. Compute 1 + K from a sum of squares, even very close to zero.
    function sample(t, shift) {
      let radius = 1, sum = 0;
      for (const [u, h] of [[2*t, 4], [2*Math.SQRT2*t - shift, 8]]) {
        radius += 2/43 * (Math.cos(u) + Math.cos(2*u)/4);
        sum += 4/43 * ((h-1)*Math.sin(u/2)**2 + (h-.25)*Math.sin(u)**2);
      }
      return [radius, sum / radius];
    }
    on(['ch-shift'], () => {
      let p = 1, q = 0;
      for (let i = 0; i < val('ch-shift'); ++i) [p, q] = [3*p + 4*q, 2*p + 3*q];
      // Shifting B by qπ/2 leaves its second phase π + πq√2 = −π/(p + q√2) mod 2π.
      const shift = Math.PI / (p + q*Math.SQRT2), X = t => 277 + t*74;
      f.clear();
      f.line(27, 20, 65, 20, 'sig'); f.text(76, 26, 'A', 'w', 'start');
      f.line(150, 20, 188, 20, 'rd'); f.text(199, 26, q ? 'B after ' + q/2 + (q === 2 ? ' turn' : ' turns') : 'B at the start', 'r', 'start');
      function panel(k, bottom, min, max, label) {
        const Y = v => bottom - 119*(v-min)/(max-min);
        f.text(27, bottom-135, label, '', 'start');
        for (const v of [min, (min+max)/2, max]) {
          f.line(X(-3), Y(v), X(3), Y(v));
          f.text(X(-3)-10, Y(v)+5, String(+v.toFixed(2)), 's', 'end');
        }
        f.line(X(0), bottom, X(0), bottom-119, 'ax');
        for (const [angle, line, dot] of [[0, 'sig', 'w'], [shift, 'rd', 'r']]) {
          f.poly(Array.from({length: 361}, (_, i) => {
            const t = i/60-3;
            return [X(t), Y(sample(t, angle)[k])];
          }), line);
          f.dot(X(0), Y(sample(0, angle)[k]), angle ? 4 : 6, dot);
        }
      }
      panel(0, 191, .88, 1.12, 'Radius of the circle');
      panel(1, 362, 0, 2, 'Tidal strength');
      f.text(277, 393, 'Time from the middle of each run', 's');
      const middle = sample(0, shift)[1];
      caption.textContent = 'Tidal strength at the middle of the run is zero in A and ' +
        middle.toFixed(Math.max(3, 2-Math.floor(Math.log10(middle)))) + ' in B. The dots eventually overlap on screen.';
    });
  },

  shape() { // u = t - x, v = t + x; what differs from place to place is a function of x alone
    const f = new Fig('#f-shape', 600, 440, 'Left: vertical stripes, a ray of light and a thin region around it. Right: the region magnified to a square, where the stripes run at the speed of light.');
    const S = 118, CX = 135, CY = 215, RX = 445, n = 7, tone = i => `stroke:none;fill:var(--${i % 2 ? 'long' : 'soft'});fill-opacity:${i % 2 ? .3 : .1}`;
    const clip = (P, a, c, up) => { const o = []; P.forEach((p, i) => { const q = P[(i + 1) % P.length], d = a(p) - c, e = a(q) - c, s = up ? 1 : -1; if (d * s >= 0) o.push(p); if (d * e < 0) o.push([p[0] + (q[0] - p[0]) * d / (d - e), p[1] + (q[1] - p[1]) * d / (d - e)]); }); return o; };
    on(['sh-t'], () => {
      const m = Math.pow(.02, val('sh-t')); f.clear();
      const L = ([u, v]) => [CX + (v - u) / 2 * S, CY - (u + v) / 2 * S], R = ([u, v]) => L([u / m, v]).map((c, i) => i ? c : c - CX + RX), box = [[-m, -1], [-m, 1], [m, 1], [m, -1]];
      for (let i = 0; i < n; i++) { const a = -1 + 2 * i / n, b = a + 2 / n; f.poly([[a, -1.5], [b, -1.5], [b, 1.5], [a, 1.5]].map(([x, t]) => [CX + x * S, CY - t * S]), 'ax', true).setAttribute('style', tone(i));
        const Q = clip(clip(box, p => (p[1] - p[0]) / 2, a, true), p => (p[1] - p[0]) / 2, b, false); if (Q.length > 2) f.poly(Q.map(R), 'ax', true).setAttribute('style', tone(i)); }
      for (const T of [L, R]) { f.poly(box.map(T), 'ax', true).setAttribute('style', 'fill:none;stroke:var(--ink);stroke-width:1.5'); f.line(...T([0, -1]), ...T([0, 1]), 'sig', 'sig'); }
      f.text(CX, 28, 'a space at rest'); f.text(RX, 28, 'the thin region, magnified'); f.text(CX, 418, 'place →', 's');
      f.text(RX, 364, m > .6 ? 'the stripes stand still' : m > .08 ? 'the stripes move' : 'the stripes run at the speed of light', 's');
    });
    const c = document.createElement('figcaption'); c.textContent = 'Time runs upwards, light at 45 degrees. Stripes: the curvature differs from place to place, and stays the same in time.'; $('#f-shape').append(c);
  },

  say() { // light coordinates (a, b); one event in the middle of each unit square, and v in place of one of them
    const f = new Fig('#f-say', 560, 470, 'Two events u and v, and two later events x and y. The events between them are counted.');
    const x = [3, 10], y = [5, 5], u = [0, 0], v = [2, 1], k = 16.5, inside = (p, q, z) => p.every((c, i) => c < z[i] && z[i] < q[i]);
    const D = []; for (let a = 0; a < 6; a++) for (let b = 0; b < 11; b++) if (a !== 2 || b) D.push([a + .5, b + .5]); D.push(v);
    [[u, 'u', 105], [v, 'v', 385]].forEach(([o, name, cx]) => {
      const P = z => [cx + (z[1] - z[0]) * k, 345 - (z[0] + z[1]) * k], n = q => D.filter(z => inside(o, q, z)).length;
      for (const [q, c] of [[x, 'sig'], [y, 'long']]) f.poly([o, [o[0], q[1]], q, [q[0], o[1]]].map(P), 'ax', true).setAttribute('style', `fill:var(--${c});fill-opacity:.13;stroke:var(--${c})`);
      for (const z of D) if (z !== v) { const e = f.dot(...P(z), 2.6), i = inside(o, x, z), j = inside(o, y, z); e.setAttribute('style', `stroke:none;fill:var(--${i ? 'sig' : j ? 'long' : 'soft'});${i || j ? '' : 'opacity:.45'}`); }
      f.line(P(v)[0] - 34, P(v)[1] + 23, ...P(v), 'ax');
      for (const [z, t, dx, dy] of [[u, 'u', 0, 26], [v, 'v', -42, 34], [x, 'x', 0, -14], [y, 'y', 0, -14]]) { f.dot(...P(z), 6); f.text(P(z)[0] + dx, P(z)[1] + dy, t, 'halo'); }
      f.text(cx + 35, 412, `from ${name} to x: ${n(x)}`, 's'); f.text(cx + 35, 434, `from ${name} to y: ${n(y)}`, 's');
      if ((name === 'u') !== (n(x) > n(y))) throw Error('say');
    });
    const c = document.createElement('figcaption'); c.textContent = 'Time runs upwards. If x were before y, both counts to x would be smaller. If y were before x, both counts to y would be. So neither is before the other.'; $('#f-say').append(c);
  },

  exact() { // signal speed equals height y, so delays are distances in the hyperbolic half-plane
    const f = new Fig('#f-exact', 620, 430, 'A rectangle in a world where signals are faster higher up, and the same rectangle magnified');
    const D = (p, q) => Math.acosh(1 + ((p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2) / (2 * p[1] * q[1]));
    const trip = (p, q) => { // quickest path: vertical, or an arc of a circle centred on y = 0
      if (Math.abs(p[0] - q[0]) < 1e-9) return [p, q];
      const c = (p[0] + q[0]) / 2 + (q[1] ** 2 - p[1] ** 2) / (2 * (q[0] - p[0])), r = Math.hypot(p[0] - c, p[1]), a = Math.atan2(p[1], p[0] - c), b = Math.atan2(q[1], q[0] - c);
      return [...Array(33)].map((_, i) => { const t = a + (b - a) * i / 32; return [c + r * Math.cos(t), r * Math.sin(t)]; }); };
    on(['ex-s'], () => {
      const s = val('ex-s'); f.clear();
      const A = [2 * s, 1 + 1.5 * s], B = [2 * s, 1 - 1.5 * s], C = [-2 * s, 1 - 1.5 * s], E = [-2 * s, 1 + 1.5 * s];
      const w = p => [125 + p[0] * 100, 330 - p[1] * 115], m = p => [450 + p[0] / s * 58, 215 - (p[1] - 1) / s * 58];
      for (let k = -14; k <= 9; k++) { const y = 330 - 115 * Math.exp(k * .1); if (y > 60) f.line(10, y, 240, y, 'ax'); }
      f.line(10, 330, 240, 330, 'th'); f.text(125, 40, 'the world'); f.text(125, 352, 'signals are slow down here', 's'); f.text(125, 384, 'lines: equal steps of delay', 's'); f.text(450, 404, 'numbers: delay divided by size', 's');
      for (let k = -40; k <= 40; k++) { const y = m([0, Math.exp(k * .5 * s)])[1]; if (y > 88 && y < 342) f.line(300, y, 600, y, 'ax'); }
      const sides = [[A, B], [B, C], [C, E], [E, A]], diag = [[A, C], [B, E]];
      for (const [p, q] of sides) { f.poly(trip(p, q).map(w), 'sig'); f.poly(trip(p, q).map(m), 'sig'); }
      for (const [p, q] of diag) f.poly(trip(p, q).map(m), 'lg');
      for (const p of [A, B, C, E]) f.dot(...m(p), 7);
      f.text(450, 40, 'the rectangle, magnified');
      const v = (p, q) => fmt(D(p, q) / s, 2), top = v(E, A), bot = v(B, C), side = v(A, B), dg = v(A, C);
      f.text(450, 82, 'top ' + top, 'halo'); f.text(450, 372, 'bottom ' + bot, 'halo'); f.text(577, 220, side, 'halo', 'start'); f.text(323, 220, side, 'halo', 'end'); f.text(450, 190, 'diagonals ' + dg, 'halo');
      $('#ex-out').innerHTML = 'In this world signals are faster higher up, so quickest paths arch upwards. In flat space the numbers would be 4, 4, 3 and 5. ' + (s < .035 ? '<b>Now they almost are.</b>' : 'Shrink the rectangle to get there.');
    });
  },

  places() { // n points, all equally far apart or in a row
    const f = new Fig('#f-places', 560, 500, 'Above, equally distant places with a line for every pair. Below, places in a row.');
    on(['pl-n'], () => {
      const n = val('pl-n'), all = n * (n + 1) / 2, P = [...Array(n)].map((_, i) => { const a = 2 * Math.PI * i / n - Math.PI / 2 + (n === 2 ? Math.PI / 2 : 0); return [280 + 140 * Math.cos(a), 165 + 140 * Math.sin(a)]; });
      f.clear();
      P.forEach((p, i) => P.slice(i + 1).forEach(q => f.line(...p, ...q, 'sig'))); P.forEach(p => f.dot(...p, 9));
      f.text(280, 345, 'all equally far apart: every pair counts');
      const X = i => 50 + 460 * i / (n - 1); for (let i = 0; i + 1 < n; i++) f.line(X(i), 420, X(i + 1), 420, 'lg'); for (let i = 0; i < n; i++) f.dot(X(i), 420, 9);
      f.text(280, 465, 'in a row: only the steps count');
      const need = n === 2 ? '4' : n === 3 ? '7' : n === 4 ? '10' : `${all - 2} to ${all}`;
      $('#pl-out').innerHTML = `<table class="grid"><tr><th></th><th>Lines drawn</th><th>Operations</th></tr><tr><th>A test for every space with ${n} places</th><td>${n * (n - 1) / 2}</td><td>${need}</td></tr><tr><th>A test for ${n} places in a row</th><td>${n - 1}</td><td>${3 * n - 2}${n > 3 ? ' or fewer' : ''}</td></tr></table>`;
    });
    const c = document.createElement('figcaption'); c.textContent = 'The upper picture is drawn flat. With more than three places equal distances do not fit in a plane.'; $('#f-places').append(c);
  },

  size() {
    const f = new Fig('#f-size', 560, 540, 'A program execution inside a diamond, shrunk');
    on(['sz-s'], () => {
      const s = val('sz-s'); f.clear(); f.line(30, 500, 30, 45, 'ax', 'ink'); f.text(30, 32, 'time', 's'); f.line(30, 500, 530, 500, 'ax', 'ink'); f.text(505, 490, 'place', 's');
      const X = x => 280 + x * 40 * s, T = t => 260 - t * 40 * s, d = 4;
      const ops = [op('A', -2.5, 'W', 'x', 1), op('A', 0, 'R', 'y'), op('B', -1.5, 'W', 'y', 1), op('B', 2.5, 'R', 'x')].map(o => ({...o, t: o.t * s}));
      const at = {A: -2 * s, B: 2 * s, x: -2 * s, y: 2 * s}, r = simulate(ops, (p, q) => Math.abs(at[p] - at[q]));
      f.line(X(-2), T(-3.2), X(-2), T(3.2), 'th'); f.line(X(2), T(-3.2), X(2), T(3.2), 'th'); f.text(X(-2), T(3.2) - 10, 'A'); f.text(X(2), T(3.2) - 10, 'B');
      f.line(X(-2), T(-2.5), X(2), T(1.5), 'sig'); f.line(X(2), T(-1.5), X(-2), T(2.5), 'sig');
      ops.forEach((o, i) => { const x = o.th === 'A' ? X(-2) : X(2), y = 260 - o.t * 40; f.dot(x, y, 3 + 3 * s, o.k === 'W' ? 'w' : 'r');
        if (s > .35) f.text(x + (o.th === 'A' ? -11 : 11), y + 5, o.k === 'W' ? `${o.loc} ← 1` : `${o.loc} → ${r[i]}`, 'm halo', o.th === 'A' ? 'end' : 'start'); });
      f.text(280, 528, `A reads ${r[1]}, B reads ${r[3]} at every size`, '');
    });
    const c = document.createElement('figcaption'); c.textContent = 'The first program again, in smaller and smaller regions of space and time.'; $('#f-size').append(c);
  },
};

// ------------------------------------------------------------- geometry helpers
function space(K) { // a surface of constant curvature K: points as vectors, their distance, and points on the shortest path
  const k = Math.sqrt(Math.abs(K)) || 1, C = K > 0 ? Math.cos : K < 0 ? Math.cosh : () => 1, S = K > 0 ? Math.sin : K < 0 ? Math.sinh : x => x, inv = K > 0 ? Math.asin : K < 0 ? Math.asinh : x => x;
  const dot = (u, v) => u[0] * v[0] + Math.sign(K) * (u[1] * v[1] + u[2] * v[2]);
  const d = (u, v) => K ? (K > 0 ? Math.acos(Math.min(1, dot(u, v))) : Math.acosh(Math.max(1, dot(u, v)))) / k : Math.hypot(u[1] - v[1], u[2] - v[2]);
  const path = (u, v, n = 24) => { const D = k * d(u, v); return [...Array(n + 1)].map((_, i) => { const a = S((1 - i / n) * D) / S(D), b = S(i / n * D) / S(D); return u.map((x, j) => a * x + b * v[j]); }); };
  return {d, path,
    above: (s, h) => [C(k * h) * C(k * s), (K ? C(k * h) : 1) * S(k * s), S(k * h)], // walk s along a straight line, then h to the side
    toStrip: u => [(K > 0 ? Math.atan2(u[1], u[0]) : K < 0 ? Math.atanh(u[1] / u[0]) : u[1]) / k, inv(u[2]) / k],
    polar: (r, a) => [C(k * r), S(k * r) * Math.cos(a), S(k * r) * Math.sin(a)], // walk r in direction a
    toPolar: u => { const q = Math.hypot(u[1], u[2]), r = (K > 0 ? Math.atan2(q, u[0]) : inv(q)) / k; return q ? [r * u[1] / q, r * u[2] / q] : [0, 0]; }};
}
function fits(P, dist, gap) { // times for a program whose values number the landings on each cell, checked by simulate(), or null
  const dl = (a, b) => 'ABCD'.includes(a) ? dist(a, b) : dist(b, a);
  const E = []; P.forEach((t, i) => t.split(' ').forEach(o => E.push({th: 'ABCD'[i], k: o[0], loc: o[1], v: +o[2]})));
  const C = [], w = (l, v) => E.findIndex(e => e.k === 'W' && e.loc === l && e.v === v), D = e => dl(e.th, e.loc);
  E.forEach((e, i) => { if (E[i + 1]?.th === e.th) C.push([i, i + 1, gap]); const n = w(e.loc, e.v + 1), s = w(e.loc, e.v);
    if (e.k === 'W') { if (n >= 0) C.push([i, n, D(e) - D(E[n]) + gap]); }
    else { if (n >= 0) C.push([i, n, gap - D(e) - D(E[n])]); if (s >= 0) C.push([s, i, D(E[s]) + D(e) + gap]); } });
  const t = E.map(() => 0); let more = true, n = 0;
  while (more && n++ <= E.length) { more = false; for (const [a, b, c] of C) if (t[a] + c > t[b] + 1e-13) { t[b] = t[a] + c; more = true; } }
  if (more) return null;
  const v = simulate(E.map((e, i) => op(e.th, t[i], e.k, e.loc, e.v)), dl); return E.every((e, i) => e.k === 'W' || v[i] === e.v) ? t : null;
}
const signed = (x, n) => (x < 0 ? '−' : '+') + Math.abs(x).toFixed(n);
function chord(kind, r, angle, n) { // shortest path between two points at radius r, as [radius, angle from the middle]
  const T = kind === 1 ? Math.tan : kind === -1 ? Math.tanh : x => x, I = kind === 1 ? Math.atan : kind === -1 ? Math.atanh : x => x;
  const h = T(r) * Math.cos(angle / 2);
  return [...Array(n + 1)].map((_, i) => { const a = -angle / 2 + angle * i / n; return [I(h / Math.cos(a)), a]; });
}
const sphChord = (r, a) => chord(1, r, a, 40), flatChord = (r, a) => chord(0, r, a, 40), hypChord = (r, a) => chord(-1, r, a, 40);
function legTime(w) { // time for a signal of speed 1 to the next of four stations on a unit circle turning at rate w along its way
  let lo = 0, hi = 8; for (let i = 0; i < 60; i++) { const t = (lo + hi) / 2; 2 * Math.abs(Math.sin((Math.PI / 2 + w * t) / 2)) > t ? lo = t : hi = t; } return lo; }
function loopTest(om) { // stations clockwise on screen: A left, x top, B right, y bottom
  const place = {A: 0, x: 1, B: 2, y: 3}, cw = legTime(-om), ccw = legTime(om), D = (p, q) => (place[q] - place[p] + 4) % 4 === 1 ? cw : ccw;
  const al = D('A', 'x') + D('x', 'B'), be = D('B', 'y') + D('y', 'A'), ga = D('A', 'y') + D('y', 'B'), de = D('B', 'x') + D('x', 'A');
  const m = Math.min(de - be, ga - al), out = {first: al + be, second: ga + de, values: null};
  if (m > 1e-9) { const h = m / 4, a = [1, 2, 3, 4].map(k => be + k * h), b = [0, h, a[3] + al, a[3] + al + h];
    out.values = simulate([op('A', a[0], 'R', 'y'), op('A', a[1], 'W', 'y', 1), op('A', a[2], 'R', 'x'), op('A', a[3], 'W', 'x', 1), op('B', b[0], 'W', 'x', 2), op('B', b[1], 'W', 'y', 2), op('B', b[2], 'R', 'x'), op('B', b[3], 'R', 'y')], D);
    if ([out.values[0], out.values[2], out.values[6], out.values[7]].join() !== '2,0,1,2') throw Error('loop test'); }
  return out;
}

// ------------------------------------------------------------- navigation
const slides = [...document.querySelectorAll('main > section')], done = new Set(); let cur = 0;
document.querySelectorAll('[data-dlg]').forEach(b => b.onclick = () => b.nextElementSibling.showModal());
const talk = slides.filter(s => !['Further', 'Reference'].includes(s.dataset.part)).length; // the slides of the talk itself
for (const s of slides.filter(s => s.dataset.needs)) { // what a further slide builds on
  const p = document.createElement('p'); p.className = 'needs'; p.innerHTML = 'Builds on ' + s.dataset.needs.split(' ').map(i => `<a class="to" href="#${i}">slide</a>`).join(' and '); s.append(p); }
for (const q of document.querySelectorAll('.quiz')) for (const b of q.querySelectorAll('button')) b.onclick = () => { q.classList.add('done'); b.classList.add('picked'); fit(); };
const parts = [...new Set(slides.map(s => s.dataset.part))];
parts.forEach(p => { const b = document.createElement('button'); b.textContent = p; b.onclick = () => go(slides.findIndex(s => s.dataset.part === p)); $('#parts').append(b); });
const jump = id => { const i = slides.findIndex(s => s.id === id); if (i === cur) return; go(i, false); history.pushState(null, '', '#' + id); }; // so that Back returns
document.querySelectorAll('a.to').forEach(a => { const id = a.hash.slice(1); a.textContent = 'slide ' + (slides.findIndex(s => s.id === id) + 1); a.onclick = e => { e.preventDefault(); jump(id); }; });
$('#count').onclick = () => { // the list of all slides
  const group = s => s.dataset.chapter ? 'Further: ' + s.dataset.chapter : s.dataset.part;
  $('#toc .l').innerHTML = [...new Set(slides.map(group))].map(p => `<div class="g"><h4>${p}</h4>${slides.map((s, i) => group(s) === p ? `<button value="${s.id}"${i === cur ? ' class="on"' : ''}><span>${i + 1}</span>${s.querySelector('h1,h2').innerHTML}</button>` : '').join('')}</div>`).join('');
  document.querySelectorAll('#toc .l button').forEach(b => b.onclick = () => { $('#toc').close(); jump(b.value); });
  $('#toc').showModal(); $('#toc .on').focus();
};
function go(i, push = true) {
  cur = clamp(i, 0, slides.length - 1); slides.forEach((s, k) => s.classList.toggle('on', k === cur)); const s = slides[cur];
  if (!done.has(s.id)) { done.add(s.id); init[s.id]?.(); }
  [...$('#parts').children].forEach(b => b.classList.toggle('on', b.textContent === s.dataset.part));
  $('#count').textContent = cur < talk ? `${cur + 1} / ${talk}` : `${cur + 1}, further`; $('#prev').disabled = !cur; $('#next').disabled = cur === slides.length - 1;
  fit(); scrollTo(0, 0); if (push) history.replaceState(null, '', '#' + s.id);
}
const MIN = 15; // text size in px. The slides of the talk may be larger than those for browsing
function fit() {
  const s = slides[cur], m = $('main'), one = innerWidth < 760; document.body.classList.toggle('scroll', one);
  for (const h of s.querySelectorAll('.hold')) { h.style.flex = ''; h.firstChild.style.width = '0'; } // measure the text without the canvas
  if (one) m.style.fontSize = m.style.lineHeight = '';
  else {
    const ok = z => { m.style.fontSize = z + 'px';
      return s.scrollHeight <= s.clientHeight + 1 && s.scrollWidth <= s.clientWidth + 1; };
    const shrink = () => { let z = cur < talk ? 24 : 20; while (z > MIN && !ok(z)) z -= .5; return ok(z); };
    m.style.lineHeight = ''; if (!shrink()) { m.style.lineHeight = 1.36; shrink(); } // small windows: closer lines before smaller text
  }
  for (const h of s.querySelectorAll('.hold')) { const w = one ? h.clientWidth : Math.min(h.clientWidth, h.clientHeight * 4 / 3); h.firstChild.style.width = w + 'px'; h.style.flex = 'none'; }
  for (const g of s.querySelectorAll('figure svg, .pane svg')) { const b = g.getBoundingClientRect(), v = g.viewBox.baseVal, k = Math.min(b.width / v.width, b.height / v.height);
    g.style.setProperty('--k', clamp(.97 / k, 1, 1.4).toFixed(3)); }
}
addEventListener('resize', fit); document.fonts?.ready.then(fit); document.fonts?.addEventListener('loadingdone', fit);
const fromHash = () => Math.max(0, slides.findIndex(s => s.id === location.hash.slice(1)));
$('#prev').onclick = () => go(cur - 1); $('#next').onclick = () => go(cur + 1);
addEventListener('hashchange', () => go(fromHash(), false));
addEventListener('keydown', e => { if (e.target.matches('input') || $('dialog[open]') || e.altKey || e.ctrlKey || e.metaKey) return;
  if (['ArrowRight', 'PageDown'].includes(e.key)) { go(cur + 1); e.preventDefault(); } if (['ArrowLeft', 'PageUp'].includes(e.key)) { go(cur - 1); e.preventDefault(); } });
// Aa menu: theme and text weight, remembered in this browser
for (const k of ['skin', 'weight']) document.querySelectorAll(`#look input[name=${k}]`).forEach(e => {
  e.checked = e.value === (document.documentElement.dataset[k] || '');
  e.onchange = () => { const r = document.documentElement; if (e.value) r.dataset[k] = e.value; else delete r.dataset[k];
    try { e.value ? localStorage.setItem('look-' + k, e.value) : localStorage.removeItem('look-' + k); } catch {} fit(); };
});
addEventListener('pointerdown', e => { if (!e.target.closest('#look')) $('#look').open = false; });
addEventListener('keydown', e => { if (e.key === 'Escape') $('#look').open = false; });
go(fromHash());
