"use strict";
const run=()=>{
let seed=3470915;const rnd=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;};let checks={cases:0,pairCounts:0,clusterCounts:0,slots:0};
for(let z=0;z<240;z++){
 const g=2+rnd(3),u=2+rnd(2),K=g**u,N=6+rnd(75);
 const decode=x=>Array.from({length:u},()=>{let y=x%g;x=Math.floor(x/g);return y;});
 const encode=x=>x.reduceRight((p,a)=>p*g+a,0);
 let orbit=[];
 for(let a=0;a<K;a+=g){let d=decode(a);for(let t=0;t<g;t++)orbit.push(encode(d.map(s=>(s+t)%g)));}
 if(new Set(orbit).size!==K)throw Error("orbit");
 const xa=Array.from({length:N},(_,i)=>orbit[i%K]),deg=Array(N).fill(0),classes=new Map(),edges=[];
 for(let p=0;p<N+3;p++){let vs=[];for(let i=0;i<1+rnd(3);i++){let j=rnd(N);if(deg[j]<3&&!vs.includes(j)){vs.push(j);deg[j]++;}} if(!vs.length)continue;
 const k=vs.map(i=>xa[i]).sort((a,b)=>a-b).join();let t=classes.get(k)??0;classes.set(k,t+1);for(const j of vs)edges.push([t%K,xa[j]]);
 }
 let counts=new Map();for(let [w,t] of edges)counts.set(w*K+t,(counts.get(w*K+t)??0)+1);
 for(let i=0;i<u;i++)for(let t=0;t<g;t++){if(xa.map(decode).filter(a=>a[i]===t).length>Math.ceil(N/g)) throw Error("cluster");checks.clusterCounts++;}
 for(let w=0;w<K;w++)for(let t=0;t<K;t++){let n=counts.get(w*K+t)??0;if(n>3*Math.ceil(N/K)/K+3*(1+K+K*(K+1)/2))throw Error("bound");checks.pairCounts++;}
 if(z<32) {
 const sigs=Array.from({length:1<<u},(_,x)=>x).filter(x=>x.toString(2).split("1").length===1+(u>>1));
 let slots=new Uint16Array(K*K);
 for(let a=0;a<K;a++)for(let b=0;b<K;b++){let A=decode(a),B=decode(b);for(let s of sigs){let t=encode(A.map((x,i)=>s&(1<<i)?B[i]:x)),w=encode(A.map((x,i)=>s&(1<<i)?x:B[i]));slots[w*K+t]++;checks.slots++;}}
 if([...slots].some(n=>n!==sigs.length))throw Error("compatible slots");
 }
 checks.cases++;
}
return checks;
};
console.log(JSON.stringify(run()));
