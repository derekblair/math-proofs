/* Exact cycle-space rank for virtual-trail crossover constraints. */
const n=12,seq=Array.from({length:n},(_,i)=>i);
function rank(rows,m) {
 const B=Array(m).fill(0);let s=0;for(let x of rows){while(x){const i=31-Math.clz32(x);if(B[i])x^=B[i];else{B[i]=x;s++;break}}}return s;
}
function compress(C,caps,U,offset){
 const pos=C.flatMap((x,i)=>(U>>x&1)?[i]:[]);
 const e=[],touch=Array(n).fill(-1),ac=[];
 for(let j=0;j<pos.length;j++){
  let i=pos[j],next=pos[(j+1)%pos.length],p=i,hasCap=false;
  do{hasCap||=caps.has(p);p=(p+1)%n;if(p!==next)touch[C[p]]=offset+j;}while(p!==next);
  if(hasCap)ac.push(offset+j);e.push([C[i],C[next]]);
 }return {e,touch,ac};
}
function model(U,B,cap) {
 const R=compress(seq,new Set(),U,0),F=compress(B,cap,U,R.e.length),E=[...R.e,...F.e],C=Array(n).fill(0),Q=[];
 E.forEach(([a,b],i)=>{C[a]^=1<<i;C[b]^=1<<i});
 for(const x of seq)if(!(U>>x&1))Q.push((1<<R.touch[x])^(1<<F.touch[x]));
 for(let i=1;i<F.ac.length;i++)Q.push((1<<F.ac[0])^(1<<F.ac[i]));
 return rank([...C,...Q],E.length)-rank(C,E.length);
}
const setup=p=>{const B=p.flat(),caps=new Set();let t=0;for(const s of p){t+=s.length;caps.add(t-1);}return [B,caps];};
const common=setup([[2,0,3,1,7,9],[4,6,10],[5,8,11]]);
if(model(15,...common)!==1)throw Error("common interval rank");
const sep=[[6,8,4],[0,10,2],[3,9,5,1,7,11]];
const positive=[];let attempts=0;
for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<6;k++){
 const parts=[i,j,k].map((a,t)=>sep[t].slice(a).concat(sep[t].slice(0,a)));
 for(let o=0;o<8;o++){
  const [B,cap]=setup(parts.map((p,t)=>o>>t&1?p.slice().reverse():p));
  for(let U=0;U<1<<n;U++){
   if(U===(1<<n)-1)continue;
   const V=seq.filter(t=>U>>t&1);if(V.length<3)continue;
   attempts++;const r=model(U,B,cap);
   if(r<=1){positive.push({parts,orientation:o,V,rank:r});if(positive.length>=3)break;}
  }
  if(positive.length>=3)break;
 }
 if(positive.length>=3)break;
}
if(attempts!==1734912||positive.length)throw Error("unexpected separated scan");
console.log(JSON.stringify({attempts,commonRank:1,separatedExamples:positive}));