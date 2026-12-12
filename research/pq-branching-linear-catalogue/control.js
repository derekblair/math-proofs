'use strict';
// Pure finite check; run with node control.js.
const ok = (key, b) => { if (!b) throw Error(key); };
const bits = n => Array.from({length: 1 << n}, (_, i) => i);
const closure = A => {
  const S = new Set([0]);
  for (const a of A) for (const b of [...S]) S.add(a ^ b);
  return [...S].sort((a,b) => a-b);
};
const I = (A,B) => A.filter(x => B.includes(x));
const J = (...spaces) => closure(spaces.flat());
const same = (A,B) => A.join(',') === B.join(',');
const value = (x,a) => { let y = x & a, b = 0; while (y) { b ^= 1; y &= y-1; } return b; };
const get = (x,A) => A.map(a=>value(x,a)).join('');
const directStates = (n,P,K,W,L) => {
  for (const x of bits(n)) {
    const got = bits(n).filter(y=>get(y,K)===get(x,K))
      .map(y=>get(y,W)+'/'+get(y,L)).sort();
    const want = bits(n).filter(y=>get(y,P)===get(x,P))
      .map(y=>get(y,W)+'/'+get(y,L)).sort();
    const v = [...new Set([...got,...want])];
    for(const a of v) ok('conditioned law',got.filter(z=>z===a).length*want.length
      ===want.filter(z=>z===a).length*got.length);
    ok('conditional fibre dimension',new Set(want).size === J(P,W).length/P.length);
  }
};
let subspaceCases = 0, publicCases = 0, conditionalChecks = 0;
const n=3, N=1<<n;
const subs = [...new Map(Array.from({length:1<<N},(_,m)=>{
  const S=closure(bits(n).filter(i=>m>>i&1)); return [S.join(','), S];
})).values()];
ok('number subspaces',subs.length===16);
for(const P of subs) for(const W of subs) for(const F of subs) for(const G of subs){
  const P1=J(P,W), K1=J(I(P1,F),I(P1,G));
  const K=J(I(P,J(W,F)), I(P,J(W,G)));
  ok('recursive intersection identity',same(K,I(P,J(W,K1))));
  for(const B of subs) if(I(B,P).length===B.length){
    const side=J(B,K);
    ok('readback intersection',same(side,I(P,J(B,W,K1))));
    ok('relative state dimension',side.length/B.length===K.length/I(B,K).length);
    publicCases++;
  }
  subspaceCases++;
  if(F.length===2 && G.length===2){directStates(n,P,K,W,K1); conditionalChecks+=N;}
}
let smallBudgetCases=0, explainableCases=0;
const triples=Array.from({length:9},(_,i)=>[Math.floor(i/3), i%3]);
const reach=(ds,rs,cap,em,ei,V)=>{
  // Enumerate exact reserve choices on each branch separately. The cap at the
  // current node is given by V; children share no mutable state.
  if(V<0 || (em&&V!==0)) return false;
  for(let i=0;i<2;i++){
    let first=false;
    for(let h=0;h<=cap[i];h++) {
      if ((ei[i]&&h!==0) || V+rs[i]<ds[i]+h) continue;
      if (h+rs[2+2*i]>=ds[2+2*i] && h+rs[3+2*i]>=ds[3+2*i]) first=true;
    }
    if(!first) return false;
  }
  return true;
};
for(let a=0;a<9**6;a++){
  let t=a, ds=[], rs=[];
  for(let i=0;i<6;i++){ ds.push(triples[t%9][0]); rs.push(triples[t%9][1]); t=Math.floor(t/9); }
  const h = [0,1].map(i=>Math.max(0,ds[2+2*i]-rs[2+2*i],ds[3+2*i]-rs[3+2*i]));
  const H = Math.max(0,ds[0]-rs[0]+h[0],ds[1]-rs[1]+h[1]);
  const feasible=Array.from({length:5},(_,z)=>reach(ds,rs,[2,2],false,[false,false],z));
  ok('minimum reserve ', feasible.indexOf(true)===H);
  smallBudgetCases++;
  if(a%89===0) for(let c=0;c<=2;c++) for(let d=0;d<=2;d++) for(let mask=0;mask<8;mask++){
    const z=(a+mask)%5, cap=[c,d], em=!!(mask&4), ei=[!!(mask&1),!!(mask&2)];
    const test=z>=H && (!em||H===0) && h.every((x,i)=>x<=cap[i]&&(!ei[i]||x===0));
    const brute=Array.from({length:z+1},(_,j)=>reach(ds,rs,cap,em,ei,j)).some(Boolean);
    ok('capacities/explainable nodes',test===brute); explainableCases++;
  }
}
// A readout-based choice: past x0 is externally revealed, but unavailable to
// the service. If x0=0 choose x1; if x0=1 choose x0 XOR x1.
const independentBranch = new Map();
for(const x of bits(2)){
  const a=value(x,1), b=value(x,a?3:2), k=[a,b].join(',');
  independentBranch.set(k,(independentBranch.get(k)||0)+1);
}
ok('four selector outcomes equiprobable',independentBranch.size===4&&[...independentBranch.values()].every(x=>x===1));
ok('exclusive union overcounts',J(I([0,1],[0,2]),I([0,1],[0,3])).length===1
                               &&I([0,1],J([0,2],[0,3])).length===2);
ok('exclusive old selector needs two words',J(I([0,1,2,3],[0,1]),I([0,1,2,3],[0,2])).length===4);
const lines = [
  'GF(2)^3 quadruples and exact reverse-edge recurrence: '+subspaceCases,
  'Public-readback subspaces and quotient identities: '+publicCases,
  'Exact conditional transition fibres / histograms: '+conditionalChecks,
  'Two-level exact reserve/edge-budget cases: '+smallBudgetCases,
  'Extra capacity and explainable-cut cases: '+explainableCases,
  'Selector, exclusive-union and old-selector regressions: PASS',
];
console.log(lines.join('\n'));
