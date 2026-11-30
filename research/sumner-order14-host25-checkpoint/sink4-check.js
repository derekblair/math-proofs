"use strict";
const n=14, pow=Array.from({length:45},(_,i)=>2**i);
function key(A,p){
 function E(v,u,s){
  const children=[];
  let n=1;
  for(const [w,e] of A[v])if(w!==u){const [q,k]=E(w,v,s);children.push([q+pow[3*k-2]*(1+(e*s===1)),k]);n+=k;}
  let q=1;
  for(const [w,k] of children.sort((a,b)=>a[1]-b[1]||a[0]-b[0]))q=q*pow[3*k]+w;
  return [2*q,n];
 }
 // p is the sole central vertex except when only one center has a positive spoke:
 // in that two-center case the central edge joins p and the positive center.
 const deg=A.map(x=>x.length),leaves=A.flatMap((e,v)=>e.length===1?[v]:[]);
 let n=A.length,l=0,r=leaves.length;
 while(n>2){n-=r-l;for(let j=l;j<r;j++)for(const [v] of A[leaves[j]])if(--deg[v]===1)leaves.push(v);l=r;r=leaves.length;}
 return Math.min(...leaves.slice(l,r).flatMap(v=>[E(v,-1,1)[0],E(v,-1,-1)[0]]));
}
const all=[],keys=new Set();
for(let a=0;a<=9;a++)for(let b=a;b<=9;b++)for(let c=b;c<=9;c++){
 const d=9-a-b-c;if(d<c)continue;
 const s=[a,b,c,d],A=Array.from({length:n},()=>[]);
 const add=(v,w)=>{A[v].push([w,1]);A[w].push([v,-1]);};
 let m=5;for(let i=1;i<=4;i++){add(i,0);for(let z=0;z<s[i-1];z++)add(i,m++);}
 const opp=Math.max(...A.flatMap(r=>[-1,1].flatMap(e=>r.some(([w,d])=>d===e&&A[w].length===1)?[r.filter(([,d])=>d===-e).length]:[])));
 if(m!==14||opp!==0)throw Error("shape");
 const k=key(A,0);keys.add(k);all.push({s,k});
}
if(keys.size!==all.length||!keys.has(1730257729240)||!keys.has(1747404560088))throw Error("canonical literal coverage");
for(let S=4;S<=100;S++){
 const D=S+3,N=2*S+7;
 if(2*D-1!==N-2||N-4-1<=D-1||S+4<=7||2*D!==N-1)throw Error("host budget");
 for(const t of [2,3])for(let k=1;k<=t;k++){
  const b=S-(t-k), upper=k*(2*b+6-(k-1));
  if(upper>=2*(k*D-Number(t===3)))throw Error("Hall integers");
 }
}
console.log(JSON.stringify({total:all.length,positive:all.reduce((acc,{s})=>(acc[s.filter(x=>x).length]++,acc),[0,0,0,0,0]),rows:all},null,2));
