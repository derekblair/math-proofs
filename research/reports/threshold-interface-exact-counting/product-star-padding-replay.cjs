'use strict';
const assert=(x,m)=>{if(!x)throw Error(m)},pc=x=>{let k=0;while(x){x&=x-1;k++}return k};
let seed=0x78a56321,rng=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let r=a%b;a=b;b=r;}return a;}
function insert(B,v){
 v=v.map(BigInt);
 for(let [i,b] of B){let f=v[i];if(!f)continue;let p=b[i];v=v.map((x,j)=>p*x-f*b[j]);let g=v.reduce((s,x)=>gcd(s,x),0n);if(g>1n)v=v.map(x=>x/g);}
 let p=v.findIndex(x=>x!==0n);if(p<0)return false;if(v[p]<0n)v=v.map(x=>-x);B.push([p,v]);return true;
}
function bank(n){let out=[];for(let a=0;a<1<<n;a++)if(pc(a)===4){let s=rng(1<<n)&a;out.push(x=>Number((x&a)===s));}return out;}
function threshold(n){let w=Array.from({length:n},()=>rng(11)-5),t=rng(2*n)-n;return x=>Number(w.reduce((s,v,j)=>s+((x>>j&1)?v:0),0)>=t);}
function pop(G,x,u,v){let c=x^u^v;return G.reduce((s,g)=>s+Math.abs(g(x)-g(c^u)-g(c^v)+g(c)),0);}
let stats={circuits:0,points:0,banks:0,discarded:0,rankChecks:0,marginChecks:0,popChecks:0,maxBits:0};
for(let n=6;n<=8;n++)for(let trial=0;trial<12;trial++){
 const m=3+rng(9),G=Array.from({length:m},()=>threshold(n)),w=G.map(()=>BigInt(rng(19)-9)),t=BigInt(rng(n*3)-n),F=bank(n);
 // Deliberately include some bank functions and a repeated gate in the old span.
 G[0]=F[trial%F.length];G[1]=G[0];
 const domain=Array.from({length:1<<n},(_,i)=>i),B=[];insert(B,domain.map(()=>1));
 G.forEach(g=>insert(B,domain.map(g)));let base=B.length,h=[];
 for(let f of F){if(insert(B,domain.map(f)))h.push(f);stats.rankChecks++;}
 assert(B.length===base+h.length&&F.length-h.length<=base,'quotient rank');
 stats.banks+=F.length;stats.discarded+=F.length-h.length;let M=BigInt(h.length+1);
 for(let x of domain){let s=G.reduce((a,g,i)=>a+BigInt(g(x))*w[i],0n),p=BigInt(h.reduce((a,f)=>a+f(x),0));assert(p>=0n&&p<M&&(s>=t)===(M*s+p>=M*t),'margin preservation');stats.points++;stats.marginChecks++;}
 for(let j=0;j<200;j++){let x=rng(1<<n),u=rng(1<<n),v=rng(1<<n)&~u;assert(pop(h,x,u,v)>=pop(F,x,u,v)-(F.length-h.length),'population loss');stats.popChecks++;}
 // Exact rank recheck in reverse gate order, avoiding dependence on selected pivot order.
 const C=[];[...G].reverse().forEach(g=>insert(C,domain.map(g)));insert(C,domain.map(()=>1));assert(C.length===base,'old rank replay');
 [...h].reverse().forEach(f=>assert(insert(C,domain.map(f)),'independence modulo old span'));assert(C.length===B.length,'quotient rank replay');
 stats.circuits++;
}
console.log(JSON.stringify(stats));