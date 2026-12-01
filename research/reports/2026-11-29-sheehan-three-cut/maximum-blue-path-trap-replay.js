'use strict';
// Independent literal four-red switch enumeration with multiplicity.
const n=28, C=[[14,4,16],[24,12,0,18,2,20,6,22,8,26,10],[23,27,21,17,15,1,25,5,9,7,11,19,13,3]];
const canon=(a,b)=>Math.min(a,b)*n+Math.max(a,b);
const colors=C.map(p=>p.map((a,i)=>[a,p[(i+1)%p.length]])), all=colors.flat();
const blue=new Set(all.map(([a,b])=>canon(a,b))), red=Array.from({length:n},(_,a)=>canon(a,(a+1)%n));
if(blue.size!==n||new Set(C.flat()).size!==n||red.some(z=>blue.has(z)))throw Error('bad graph');
let balanced=0,ham=0,cuts=0;
for(const o of colors[0])for(const p of colors[1])for(let j=0;j<colors[2].length;j++)for(let k=j+1;k<colors[2].length;k++){
 cuts++;const sel=[o,p,colors[2][j],colors[2][k]],z=sel.map(([a,b])=>canon(a,b));
 const need=Array(n).fill(0);for(const v of sel.flat())need[v]++;
 const e=Array.from({length:n},(_,a)=>a).filter(a=>need[a]&&need[(a+1)%n]);
 function rec(i,chosen){
  if(chosen.length===4){
   if(need.some(x=>x))return;
   balanced++;
   const P=Array.from({length:n},(_,a)=>a);function get(a){while(P[a]!==a)a=P[a];return a;}
   for(const [a,b] of all)if(!z.includes(canon(a,b)))P[get(a)]=get(b);
   for(const a of chosen)P[get(a)]=get((a+1)%n);
   if(P.every((_,a)=>get(a)===get(0)))ham++;return;
  }
  for(let j=i;j<e.length;j++){
   const a=e[j],b=(a+1)%n;if(!need[a]||!need[b])continue;
   need[a]--;need[b]--;rec(j+1,[...chosen,a]);need[a]++;need[b]++;
  }
 }
 rec(0,[]);
}
const witness=[0,27,23,3,4,14,16,15,17,21,20,6,22,8,26,10,24,12,13,19,11,7,9,5,25,1,2,18];
const w=witness.map((v,i)=>canon(v,witness[(i+1)%n]));
if(new Set(witness).size!==n||w.some(z=>!blue.has(z)&&!red.includes(z))||w.filter(z=>red.includes(z)).length!==6||!w.includes(canon(0,n-1)))throw Error('missing larger witness');
if(ham||balanced!==11)throw Error('wrong certificate');
console.log(JSON.stringify({n,cuts,balanced,ham,witnessRed:6}));