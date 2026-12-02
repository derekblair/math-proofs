"use strict";
const ok=(x,m)=>{if(!x)throw Error(m)};
const path=p=>p.slice(0,-1).map((x,i)=>[x,p[i+1]]);
const cycle=p=>[...path(p),[p.at(-1),p[0]]];
const edge=(x,y)=>x<y?`${x},${y}`:`${y},${x}`;
function adj(n,es){const a=Array.from({length:n},()=>[]);for(const [x,y]of es){ok(x>=0&&x<n&&y>=0&&y<n&&x!==y&&!a[x].includes(y),"not simple");a[x].push(y);a[y].push(x)}return a}
const local=[[0,1,2],[3,4,5,6,7]].flatMap(path),p=[7,5,1,6,4,2,3,0];
function countMasks(n,re,bc){
 const R=adj(n,re),B=adj(n,bc.flatMap(cycle));let independent=0,good=0;
 for(let m=1;m<1<<n;m++){
  const a=i=>Boolean(m>>i&1);
  if(re.some(([i,j])=>a(i)&&a(j)))continue;
  independent++;
  if(R.every((is,i)=>!a(i)||is.every(j=>B[j].some(a))))good++;
 }
 return {independent,good};
}
function certificate(){
 const B=adj(8,cycle(p)),C=[];
 for(const [i,j] of local){
  C.push([-i-1,-j-1],[-i-1,...B[j].map(a=>a+1)],[-j-1,...B[i].map(a=>a+1)]);
 }
 const cert=[
  [1,[-1,-3,-5,4,7,-6,-8],[-7,6,1]], [3,[-5,-6,-8,-7,-1,-3],[-4,7,3]],
  [4,[-6,8,-7,-1,-3],[-5,3,1]], [5,[-7],[-6,2,5]], [6,[8],[-7,-8]],
  [7,[-1,-3],[-8,2,5]], [0,[],[-1,6,7]], [2,[],[-3,6,7]]
 ];
 const sorted=xs=>xs.slice().sort((a,b)=>a-b).join(",");
 const Z=new Set;
 for(const [i,seq,bad] of cert){
  const s=new Set([...Z,i+1]);ok(!Z.has(-i-1),"repeated seed");
  for(const x of seq){
   ok(!s.has(x)&&!s.has(-x)&&C.some(c=>c.includes(x)&&c.every(y=>y===x||s.has(-y))),"not unit");
   s.add(x);
  }
  ok(C.some(c=>sorted(c)===sorted(bad))&&bad.every(x=>s.has(-x)),"no falsification");
  Z.add(-i-1);
 }
 return Z.size;
}
function sun(rim,bc){
 const n=rim.length;
 const RR=cycle([...Array(2*n).keys()]);
 const loc=new Map(rim.map((x,i)=>[x,2*i]));
 const valley=Array.from({length:n},(_,i)=>2*i+1);
 const blue=[...bc.map(c=>c.map(x=>loc.get(x))),valley];
 const FB=blue.flatMap(cycle),G=adj(2*n,[...RR,...FB]);
 ok(G.every(a=>a.length===4),"not quartic");let tested=0;
 for(let i=0;i<2*n;i++)for(let j=i+1;j<2*n;j++)for(let k=j+1;k<2*n;k++){
  const seen=new Set([i,j,k]);let u=G.findIndex((_,x)=>!seen.has(x)),Q=[u];seen.add(u);
  for(let l=0;l<Q.length;l++)for(const x of G[Q[l]])if(!seen.has(x)){seen.add(x);Q.push(x)}
  ok(seen.size===2*n,"3-cut");tested++;
 }
 let cuts=0;
 for(let x=0;x<2*n;x++)for(let s=2;s<=2*n-2;s++){
  const inA=y=>(y-x+2*n)%(2*n)<s;
  if(FB.filter(([i,j])=>inA(i)!==inA(j)).length<=2)cuts++;
 }
 for(let a=1;a<(1<<blue.length)-1;a++){
  const A=new Set(blue.filter((_,i)=>a>>i&1).flat());
  if(A.size>=2&&A.size<=2*n-2&&RR.filter(([i,j])=>A.has(i)!==A.has(j)).length<=4)cuts++;
 }
 ok(cuts===0,"nontrivial <=4 cut");
 return {vertices:2*n,blue:bc.length+1,tripleCutsTested:tested,cuts};
}
const l=countMasks(8,local,[p]);ok(l.independent===64&&l.good===0&&certificate()===8,"local");
const isolated12=[[5,3,6,9],[10,7,11,1],[2,4,8,0]],natural=Array.from({length:12},(_,i)=>i);
const S=countMasks(12,cycle(natural),isolated12);ok(S.independent===321&&S.good===0,"24-vertex alternative fixture");
const replay=[];
for(let q=2;q<=5;q++){
 const id=(first,last)=>Array.from({length:q},(_,j)=>Array.from({length:last-first},(_,t)=>8*j+first+t)).flat();
 const bc=Array.from({length:q},(_,j)=>p.map(x=>8*j+x));
 replay.push(sun([...id(0,3),...id(3,8)],bc));
}
console.log({local:l,independent24:S,finite24:sun(natural,isolated12),replay});