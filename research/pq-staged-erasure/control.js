'use strict';
const ok=(key,b)=>{if(!b)throw Error(key);};
const bits=n=>Array.from({length:1<<n},(_,i)=>i);
const weight=x=>{let s=0;while(x){s++;x&=x-1;}return s;};
const lists=(n,r)=>{const out=[];function go(path,used){out.push(path);if(path.length<r)for(let i=0;i<n;i++)if(!used.has(i))go([...path,i],new Set([...used,i]));}go([],new Set());return out;};
const family=(n,s)=>bits(s).filter(x=>weight(x)===Math.floor(s/2)).slice(0,n);
const count=(m,k)=>k===0?1:k>m?0:count(m-1,k-1)+count(m-1,k);
const sub=(i,j)=>(i&~j)===0;
let cases=0;
for(const [n,r,s] of [[3,2,3],[5,3,4],[10,4,5],[64,2,8]]){
  const C=family(n,s);
  ok('enough distinct masks',C.length===n&&new Set(C).size===n);
  for(const path of lists(n,r))for(let i=0;i<n;i++){
    const got=Array.from({length:r},(_,j)=>j>=path.length?C[i]:(C[i]&~C[path[j]])).every(Boolean);
    ok('exact label survival',got===!path.includes(i));cases++;
  }
}
let fixedCases=0;
for(let m=1;m<=4;m++)for(let r=1;r<=2;r++){
  const masks=bits(m), histories=bits(3).filter(x=>weight(x)<=r);
  for(const a of masks)for(const b of masks)for(const c of masks){
    const E=[a,b,c];
    const D=histories.map(H=>E.reduce((v,x,i)=>v|((H>>i&1)?x:0),0));
    let cover=true, monotonePossible=true;
    for(let i=0;i<3;i++)for(let p=0;p<histories.length;p++)if(!(histories[p]>>i&1)){
      if(sub(E[i],D[p]))cover=false;
      for(let q=0;q<histories.length;q++)if((histories[q]>>i&1)&&sub(D[q],D[p]))monotonePossible=false;
    }
    ok('fixed footprints equivalent to monotone feasibility',cover===monotonePossible);fixedCases++;
  }
}
const nf=(C,i,b)=>[0,1,2,3].filter(j=>C[i]>>j&1).map(j=>4*b+j);
let histCases=0;
for(const path of lists(4,2)){
  const C=family(4,4);
  for(const i of path){
    const j=path.indexOf(i);
    const inds=nf(C,i,0).concat(nf(C,i,1));
    const live=inds.map((x,k)=>[x,k]).filter(([x])=>Math.floor(x/4)>=path.length||!(C[path[Math.floor(x/4)]]>>(x%4)&1));
    ok('selected bank all erased',live.every(([x])=>Math.floor(x/4)!==j));
    const view=new Map();
    // Two independently uniform envelope shares. Four independent copy masks.
    // In the switched game every raw KEM output of the chosen bank has been
    // replaced by a fresh, hidden uniform bit and unused raw values omitted.
    for(const x of bits(6)){
      const share=[x&1,x>>1&1], M=share[0]^share[1], raw=Array.from({length:4},(_,k)=>x>>(2+k)&1);
      const pad=inds.map((_,k)=>raw[k]^share[Math.floor(k/2)]).join('');
      const key=pad+'/'+live.map(([,k])=>raw[k]).join('');
      if(!view.has(key))view.set(key,[0,0]);view.get(key)[M]++;
    }
    ok('hidden bank makes whole secret exactly independent', [...view.values()].every(([a,b])=>a===b));
    histCases++;
  }
}
ok('m cap and one-bank exact bound',count(7,3)<64&&count(8,4)>=64);
ok('two retire abstract states',1+64+count(64,2)===2081&&2081>2**11);
ok('stronger antichain lower',count(13,6)===1716 && count(64,2)===2016 && count(14,7)===3432);
ok('matched finite static-union separation',count(33,2)===528 && 528>512 && count(11,5)===462 && count(12,6)===924 && 31*12===372);
ok('same-signature costs in the strict finite example',512*2400===1228800 && 372*2400===892800 && 186*1120===208320);
const origN=64, r=2, slots=16, mCt=1088, wrap=32, ek=1184, dk=2400;
const saving=(origN-slots)*ek, per=(r*4-1)*(mCt+wrap);
ok('costs',slots*dk===38400 && origN*dk===153600 && slots*ek===18944 && origN*ek===75776
   && saving===56832&&per===7840&&saving>7*per&&saving<8*per);
const out=[
  'Staged ordered-history by label checks: '+cases,
  'Arbitrary monotone vs fixed-union exact feasibility: '+fixedCases,
  'Exact full-snapshot and retired test secret histograms: '+histCases,
  'Sperner, arbitrary availability-state, costs, and crossover: PASS',
].join('\n')+'\n';
process.stdout.write(out);
