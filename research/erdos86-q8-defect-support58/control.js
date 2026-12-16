'use strict';
const text=x=>console.log(JSON.stringify(x));
const assert=x=>{if(!x)throw Error('replay')};
const E=41, MAX=2*E,T=39;
const pc=x=>x.toString(2).replace(/0/g,'').length;
const V=[...Array(128).keys()].sort((a,b)=>pc(a)-pc(b)||(a===b?0:((a&(a^b)&-(a^b))?-1:1)));
const H=[0],S=new Set();for(const x of V){S.add(x);for(let j=0;j<7;j++)S.add(x^(1<<j));H.push(S.size)}
const f=t=>H.findLastIndex(x=>x<=t), g=[0];for(let i=0;i<256;i++)g.push(g.at(-1)+pc(i));
const types=[[1,2,2,0]];
for(let e=2;e<=E;e++){
 const v=e+1;
 if(e<=28)types.push([e,v,1,Math.min(2*[0,0,1,3,6,10,15,21,20,21,25,30,36,34,39,45,48,44,41,39,36,36,31,27,24,18,12,6,0][e],8*(v-2))]); // Star (inc P3)
 if(e>=3)types.push([e,v,e===3?4:2,8*(v-4)]); // Other trees (P4 invertible)
 if(e===3)types.push([3,3,3,0]); // Triangle invertible whenever signs nonzero
 for(let v=4;v<=e;v++)if(e<=v*(v-1)/2)types.push([e,v,0,8*(v-2)]); // Remaining connected nontrees
}
const D=Array.from({length:E+1},()=>Array.from({length:MAX+1},()=>new Int16Array(T+1).fill(-1)));D[0][0][0]=0;
for(let e=0;e<E;e++)for(let v=0;v<=2*e;v++)for(let k=0;k<=T;k++)if(D[e][v][k]>=0){
 for(const [a,b,c,h] of types)if(e+a<=E&&k+c<=T){D[e+a][v+b][k+c]=Math.max(D[e+a][v+b][k+c],D[e][v][k]+h);}
}
function cap(s,k){return Math.max(...D[E][s].slice(0,k+1));}
let N=[], max=0;
for(let s=1;s<=MAX;s++)for(let t=1;t<=MAX;t++){const p=cap(s,f(t)),q=cap(t,f(s));if(p<0||q<0)continue;if(Math.max(8*s-p,8*t-q)>g[s+t])continue;N.push([s,t,p,q]);max=Math.max(max,s,t);}
const fringe=N.filter(r=>Math.max(r[0],r[1])>=59);
assert(max===60&&N.length===1585&&JSON.stringify(fringe)==='[[59,59,88,88],[60,60,80,80]]');
assert(H[21]===59&&f(60)===23&&f(59)===21&&g[120]===404);
text({types:types.length,pairs:N.length,max,fringe,H21:H[21],f60:f(60),f59:f(59),g120:g[120]});
for(const d of [59,60]){
 const keep=[], maxf=f(d), minb=8*d-g[2*d], seq=[];
 function rec(j,e,v,k,h){
   if(e===E){if(v===d&&h>=minb)keep.push(seq.map(x=>types[x]));return;}
   if(v>d||v+2*(E-e)<d||k>maxf)return;
   const cc=Math.max(...D[E-e][d-v].slice(0,maxf-k+1));if(cc<0||h+cc<minb)return;
   for(let n=j;n<types.length;n++){const [a,b,c,w]=types[n];if(e+a>E||v+b>d||k+c>maxf)continue;seq.push(n);rec(n,e+a,v+b,k+c,h+w);seq.pop();}
 }
 rec(0,0,0,0,0);
 const summary=keep.map(ks=>{
   assert(ks.every(([e,v,k])=>v===e+1&&k===(e===1?2:1)));
   const roster=ks.map(k=>k[0]), counts={}; for(const e of roster)counts[e]=(counts[e]??0)+1;
   let f=roster.reduce((u,e)=>u*BigInt(16-e),1n), sf=1n;
   for(let p=2n;p<=f;p++){let n=0;while(f%p===0n){f/=p;n++;}if(n%2)sf*=p;}
   return {counts,squarefree:Number(sf),boundary:ks.reduce((u,row)=>u+row[3],0)};
 });
 const expected=d===59?[2310,210,65,858,2730,3,14]:[42,385,1,195];
 assert(JSON.stringify(summary.map(x=>x.squarefree))===JSON.stringify(expected));
 text({d, maxf, minb, summary});
}
