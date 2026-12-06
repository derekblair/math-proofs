"use strict";
function check() {
function pop(mask) {
  let n=0;
  while (mask) { mask &= mask-1; n++; }
  return n;
}
function* each(mask) {
  while (mask) {
    const bit=mask&-mask;
    mask ^= bit;
    yield 31-Math.clz32(bit);
  }
}
function connect(a,x,y) { a[x] |= 1<<y; a[y] |= 1<<x; }
function toggle(a,x,y) { a[x] ^= 1<<y; a[y] ^= 1<<x; }
function hamiltonPath(a,x,y,unused) {
  if (!unused) return !!(a[x]&(1<<y));
  for (const z of each(a[x]&unused)) {
    if (hamiltonPath(a,z,y,unused^(1<<z))) return true;
  }
  return false;
}

function sevenCore() {
  const four=[], edges=[];
  for (let mask=0; mask<128; mask++) if (pop(mask)===4) four.push(mask);
  for (let i=0; i<7; i++) for (let j=i+1; j<7; j++) edges.push([i,j]);
  let checked=0, exceptional=0, upgraded=0;
  for (let e=0; e<edges.length; e++) for (let f=e+1; f<edges.length; f++) {
    const core=Array.from({length:10},(_,i)=>i<7?127^(1<<i):0);
    toggle(core,...edges[e]); toggle(core,...edges[f]);
    for (const x of each(15)) connect(core,7,x);
    for (let i=0; i<four.length; i++) for (let j=i; j<four.length; j++) {
      const a=core.slice();
      for (const x of each(four[i])) connect(a,8,x);
      for (const x of each(four[j])) connect(a,9,x);
      checked++;
      if (hamiltonPath(a,0,0,1022)) continue;
      if (a[8]!==15 || a[9]!==15 || [...edges[e],...edges[f]].some(x=>x<4)) {
        throw new Error("Unexpected seven-core exception");
      }
      exceptional++;
      for (let u=7; u<10; u++) for (let x=4; x<7; x++) {
        connect(a,u,x);
        if (!hamiltonPath(a,0,0,1022)) throw new Error("Missing upgrade cycle");
        toggle(a,u,x);
        upgraded++;
      }
    }
  }
  if (checked!==132300 || exceptional!==3 || upgraded!==27) throw new Error("Seven-core census");
  return {checked,exceptional,upgraded};
}

function nineCore() {
  const others=[];
  for (let x=2; x<9; x++) for (let y=x+1; y<9; y++) others.push([x,y]);
  let checked=0, eligible=0, testedTriples=0;
  function test(a) {
    checked++;
    if (a.some(row=>pop(row)<2)) return;
    eligible++;
    const endpoints=Array(9).fill(0);
    for (let x=0; x<9; x++) for (let y=x+1; y<9; y++) {
      if (hamiltonPath(a,x,y,511^(1<<x)^(1<<y))) connect(endpoints,x,y);
    }
    for (let x=0; x<9; x++) for (let y=x+1; y<9; y++) for (let z=y+1; z<9; z++) {
      if (!((endpoints[x]&((1<<y)|(1<<z))) || (endpoints[y]&(1<<z)))) {
        throw new Error("Three endpoints without a Hamilton path");
      }
      testedTriples++;
    }
  }
  for (let n0=0; n0<=7; n0++) for (let n1=0; n1<=7-n0; n1++) {
    for (let n2=0; n2<=7-n0-n1; n2++) {
      const n3=7-n0-n1-n2, incident=1+n1+n2+2*n3;
      if (incident<6 || incident>8) continue;
      const a=Array.from({length:9},(_,i)=>511^(1<<i));
      toggle(a,0,1);
      const kinds=[...Array(n0).fill(0),...Array(n1).fill(1),...Array(n2).fill(2),...Array(n3).fill(3)];
      for (let v=2; v<9; v++) for (let x=0; x<2; x++) if (kinds[v-2]&(1<<x)) toggle(a,x,v);
      function visit(first,deletions) {
        test(a);
        if (deletions===8) return;
        for (let e=first; e<others.length; e++) {
          toggle(a,...others[e]); visit(e+1,deletions+1); toggle(a,...others[e]);
        }
      }
      visit(0,incident);
    }
  }
  if (checked!==3156 || eligible!==3106 || testedTriples!==260904) throw new Error("Nine-core census");
  return {checked,eligible,testedTriples};
}
return {sevenCore:sevenCore(), nineCore:nineCore()};
}
console.log(JSON.stringify(check()));
