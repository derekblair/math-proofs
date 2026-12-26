"use strict";
const assert=require("node:assert/strict");
const rows=[[4,2637670,3956505,17913011,17913001],[5,2071274,4142549,18285098,18285088],[6,1708618,4271546,18543092,18543082],[7,1455437,4366313,18732626,18732616],[8,1268275,4438963,18877927,18877917],[9,1124121,4496485,18992970,18992960],[10,1009598,4543191,19086382,19086372]];
const prev=[18290000n,18810000n,19160000n,19420000n,19620000n,19770000n,19910000n];
const S=10000000n;
function cert(r, f, L, T){
 const h=S-L,z=S-T,p=S*h,q=z*(S+h);
 return L>0n&&T>0n&&L<=S/2n&&((r-1n)*L+S<=f)&&2n*T+S<=f&&4n*h*(f-S-h)>=L*L&&(p>=q?S+h<=f:(p+q)**2n<=4n*p*z*f);
}
function maxed(r,F){return [(F-S)/(r-1n),(F-S)/2n];}
for(let i=0;i<rows.length;i++){
 const [r,L,T,F,opt]=rows[i].map(BigInt);
 assert(cert(r,F,L,T)&&F<prev[i]);
 assert.deepEqual([L,T],maxed(r,F));
 assert(cert(r,opt,...maxed(r,opt)));
 assert(!cert(r,opt-1n,...maxed(r,opt-1n)));
}
const V=n=>Array.from({length:n},(_,i)=>i);
function partitions(A){if(!A.length)return [[]];const [v,...B]=A;return partitions(B).flatMap(P=>[[[v],...P],...P.map((_,i)=>P.map((L,j)=>i===j?[v,...L]:L))]);}
const mu=P=>P.reduce((x,C)=>x*((C.length-1)%2?-1:1)*V(C.length-1).reduce((r,i)=>r*(i+1),1),1);
let state=7982331;const rng=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return (state>>>20)%5-2;};
const stat={fixtures:0,pureStarLeafQuotients:0,mergedLeftCases:0,meaningfulInjective:0,liveSignedZeroes:0};
for(let t=3;t<=9;t++){
 const R=V(t+3),left=[0,2],center=1,leaf=R.slice(3),P=partitions(leaf),N=t+7, S=V(N);
 const edges=[[0,1],[1,2],...leaf.flatMap(j=>[[0,j],[1,j],[2,j]])];
 for(let trial=0;trial<3;trial++){
  const D=R.map(i=>i===0?[0,1]:i===2?[0,2]:i===1?[3,4]:[5,i+3]);
  const all=edges.map(([i,j])=>[i,j,S.map(()=>S.map(rng))]),U=R.map(()=>S.map(rng));
  const literal=A=>U.reduce((z,u,i)=>z*u[A[i]],1)*all.reduce((z,[i,j,M])=>z*(A[i]===A[j]?0:M[A[i]][A[j]]),1);
  let dir=0,A=[];
  function cur(i){if(i===R.length){const s=literal(A);dir+=s;if(!s)stat.liveSignedZeroes++;return;}for(const a of D[i])if(!A.includes(a)){A.push(a);cur(i+1);A.pop();}}
  cur(0);if(dir)stat.meaningfulInjective++;
  let inv=0;
  for(const Pr of P){
   stat.pureStarLeafQuotients++;
   for(const Pl of [[[0,2]],[[0],[2]]]){
    if(Pl.length===1)stat.mergedLeftCases++;
    const blocks=[...Pl, [center], ...Pr], I=new Map(blocks.flatMap((C,i)=>C.map(j=>[j,i])));
    const k=Pl.length;
    assert(edges.every(([i,j])=>I.get(i)!==I.get(j)));
    const live=new Set(edges.map(([i,j])=>[I.get(i),I.get(j)].sort((a,b)=>a-b).join(",")));
    const want=new Set();
    for(let i=0;i<k;i++)for(let j=k;j<blocks.length;j++)want.add(i+","+j);
    for(let j=k+1;j<blocks.length;j++)want.add(k+","+j);
    assert.equal(live.size,want.size);for(const e of want)assert(live.has(e));
    const Allowed=blocks.map(C=>D[C[0]].filter(a=>C.every(j=>D[j].includes(a))));
    let nrm=0,Z=[];
    function visit(i){
     if(i===blocks.length){nrm+=literal(R.map(j=>Z[I.get(j)]));return;}
     for(const z of Allowed[i]){Z.push(z);visit(i+1);Z.pop();}
    }
    visit(0);inv+=mu(Pl)*mu(Pr)*nrm;
   }
  }
  assert.equal(inv+0,dir+0);stat.fixtures++;
 }
}
assert(Object.values(stat).every(x=>x>0));console.log(JSON.stringify(stat));
console.log("same-model exact rational schedule and predecessor comparisons PASS");
