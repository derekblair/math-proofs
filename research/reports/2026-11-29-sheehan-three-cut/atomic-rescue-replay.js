"use strict";
function assert(b,m){if(!b)throw Error(m);}
const range=n=>Array.from({length:n},(_,i)=>i);
function adjWord(w){
 const pos={};w.forEach((x,i)=>(pos[x]??=[]).push(i));
 return range(Object.keys(pos).length).map(i=>range(Object.keys(pos).length).map(j=>{
  const [a,b]=pos[i],[c,d]=pos[j];return (a<c&&c<b)!==(a<d&&d<b);
 }));
}
function binaryRank(A){
 const n=A.length;let k=0;
 const rows=A.map(r=>r.reduce((x,b,i)=>x|(b?1n<<BigInt(i):0n),0n));
 for(let j=0;j<n;j++){
  const bit=1n<<BigInt(j), p=rows.findIndex((x,i)=>i>=k&&(x&bit)!==0n);
  if(p<0)continue;
  [rows[p],rows[k]]=[rows[k],rows[p]];
  for(let i=k+1;i<n;i++)if(rows[i]&bit)rows[i]^=rows[k];
  k++;
 }
 return k;
}
function componentCount(n,edges,active) {
 const V=active??range(n), A=new Map(V.map(v=>[v,[]]));
 for(const [u,v] of edges){A.get(u).push(v);A.get(v).push(u);}
 assert([...A.values()].every(ns=>ns.length===2),"graph not two-regular");
 const seen=new Set();let c=0;
 for(const v of V)if(!seen.has(v)){
   c++;seen.add(v);const q=[v];
   for(const u of q)for(const w of A.get(u))if(!seen.has(w)){seen.add(w);q.push(w);}
 }
 return c;
}
function construct(w){
 const s=w.length/2, interact=adjWord(w), p=Array(s),q=Array(s);
 let last=-4;
 for(const j of w){
   const wanted=p[j]===undefined?0:1;
   let next=last+4;if(next%2!==wanted)next++;
   if(wanted===0)p[j]=next;else q[j]=next;
   last=next;
 }
 // Even-sized shores, with spare vertices for the required blue cycles.
 const n=4*Math.ceil((last+12)/4);
 const red=range(n).map(i=>[i,(i+1)%n]);
 const atoms=range(s).map(i=>({drop:[p[i],q[i]],add:[[p[i],q[i]+1],[p[i]+1,q[i]]]}));
 const addAll=atoms.flatMap(x=>x.add), dropAll=new Set(atoms.flatMap(x=>x.drop));
 assert(!dropAll.has(n-1),"mark lost");
 const sho=(a,c)=>a.filter(([u])=>u%2===c).flat();
 const o=sho(addAll,0),e=sho(addAll,1),oS=new Set(o),eS=new Set(e);
 const leftO=range(n).filter(i=>!(i%2)&&!oS.has(i));
 const firstBlue=o.concat(leftO.slice(0,1)), secondBlue=leftO.slice(1), thirdBlue=e.concat(range(n).filter(i=>i%2&&!eS.has(i)));
 assert(firstBlue.length>=3&&firstBlue.length%2===1&&secondBlue.length>=3&&secondBlue.length%2===1&&thirdBlue.length>=4&&thirdBlue.length%2===0,"wrong blue type");
 const ring=R=>R.map((x,i)=>[x,R[(i+1)%R.length]]);
 const blue=[firstBlue,secondBlue,thirdBlue].flatMap(ring);
 const nk=([u,v])=>Math.min(u,v)*n+Math.max(u,v), keys=new Set(red.concat(blue).map(nk));
 assert(keys.size===2*n&&addAll.every(e=>keys.has(nk(e))),"wrong host factors");
 for(const a of atoms){
  const minus=red.filter(([u])=>a.drop.includes(u));
  const plus=a.add;
  assert(componentCount(n,minus.concat(plus),plus.flat())===1,"atom not single alternating circuit");
  assert(componentCount(n,red.filter(([u])=>!a.drop.includes(u)).concat(plus))===2,"atom does not split into two");
 }
 const patches=componentCount(n,red.filter(([u])=>!dropAll.has(u)).concat(addAll));
 const expected=1+s-binaryRank(interact);
 assert(patches===expected,"interaction nullity prediction failed");
 return {s,n,patches};
}
function path(s){if(s===1)return [0,0];const w=[0];for(let i=1;i<s;i++)w.push(i,i-1);w.push(s-1);return w;}
const paths=range(63).map(i=>construct(path(i+2)));
let seed=0xa192b64;function rand(k){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>11)%k;}
let random=0,rescues=0;
for(let t=0;t<220;t++){
 const s=2+rand(13),w=range(2*s).map(i=>i%s);
 for(let j=w.length-1;j>0;j--){const k=rand(j+1);[w[j],w[k]]=[w[k],w[j]];}
 const p=construct(w);random++;if(p.patches===1)rescues++;
}
console.log(JSON.stringify({paths:paths.length,largest:paths.at(-1),random,rescues}));
