'use strict';
const assert=require("node:assert/strict");
function control(L,mods) {
  let checks=0;
  let counts={direct:0,merge:0,commutator:0};
  const zero=mods.map(()=>0), plus=(x,y)=>x.map((a,i)=>(a+y[i])%mods[i]);
  const neg=x=>x.map((a,i)=>(mods[i]-a)%mods[i]);
  const same=(x,y)=>x.every((a,i)=>a===y[i]);
  const all=mods.reduce((a,m)=>a.flatMap(x=>Array.from({length:m},(_,i)=>[...x,i])),[[]]);
  const forward=(nodes,volts)=>nodes.slice(0,-1).map((x,i)=>[x,nodes[i+1],volts[i]]);
  const backwards=path=>[...path].reverse().map(([x,y,z])=>[y,x,neg(z)]);
  const at=(s,n)=>Array.from({length:n},(_,i)=>s+i);
  const Avertices=[0,...at(1,L-1),0], Dvertices=[100,...at(101,L-1),100];
  const Pvertices=[0,...at(200,L-1),100];
  for(const a of all) for(const b of all) {
    const A=forward(Avertices,[...Array(L-1).fill(zero),a]);
    const D=forward(Dvertices,[...Array(L-1).fill(zero),b]);
    const P=forward(Pvertices,[...Array(L-1).fill(zero),mods.map(m=>1%m)]);
    const B=P.concat(D,backwards(P));
    let word, expected;
    if(same(a,zero)) {word=A;expected=L;counts.direct++;}
    else if(same(b,zero)){word=D;expected=L;counts.direct++;}
    else if(same(a,b)){word=A.concat(backwards(B));expected=4*L;counts.merge++;}
    else if(same(a,neg(b))){word=A.concat(B);expected=4*L;counts.merge++;}
    else{word=A.concat(B,backwards(A),backwards(B));expected=8*L;counts.commutator++;}
    let v=word[0][0], f=zero, visits=new Set();
    for(const [x,y,z] of word){
      assert.equal(v,x);
      const key=JSON.stringify([v,f]);
      assert(!visits.has(key));
      visits.add(key);
      v=y; f=plus(f,z);
    }
    assert.equal(visits.size,expected);
    assert.equal(v,word[0][0]);
    assert(same(f,zero));
    checks++;
  }
  return {checks,counts};
}
let checks=0, totals={direct:0,merge:0,commutator:0};
for(const L of [4,8,16]) for(const mods of [...Array.from({length:18},(_,i)=>[i+2]),[2,2],[2,4],[3,3],[3,5]]){
  const out=control(L,mods); checks+=out.checks;
  for(const k of Object.keys(totals))totals[k]+=out.counts[k];
}
console.log("PASS",checks,"independent voltage-lift cases",totals);
