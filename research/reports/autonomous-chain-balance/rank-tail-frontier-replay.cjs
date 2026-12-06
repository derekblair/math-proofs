"use strict";
const pop=x=>{let c=0;while(x){x&=x-1;c++}return c};
function rankHist(p,v,u){
 const Q=p.map((a,i)=>i).filter(i=>i!==v&&i!==u),m=Q.length,all=(1<<m)-1,pre=Q.map(i=>Q.reduce((z,j,k)=>z|((p[i]&(1<<j))?(1<<k):0),0));
 let V=0,U=0;Q.forEach((i,k)=>{if(p[i]&(1<<v))V|=1<<k;if(p[i]&(1<<u))U|=1<<k});
 const comp=Array(1<<m).fill(0n),ways=Array(1<<m).fill(0n),hist=Array((1<<m)*(m+2)).fill(0n);
 comp[all]=1n;for(let s=all-1;s>=0;s--)for(let j=0;j<m;j++)if(!(s&(1<<j))&&(pre[j]&~s)===0)comp[s]+=comp[s|(1<<j)];
 let kH=Array(m+2).fill(0n),lH=Array(m+2).fill(0n);ways[0]=1n;
 for(let s=0;s<=all;s++){if(!ways[s])continue;let rank=pop(s)+1;
   if(s===all){if(U===0){kH[rank]+=ways[s];for(let j=1;j<rank;j++)lH[rank-j]+=hist[s*(m+2)+j];if(V===0)lH[0]+=ways[s]}continue}
   for(let j=0;j<m;j++){let bit=1<<j;if((s&bit)||(pre[j]&~s))continue;let t=s|bit;ways[t]+=ways[s];
     if(!(s&U)&&((bit&U)!==0)){kH[rank]+=ways[s]*comp[t];if(!(s&V))lH[0]+=ways[s]*comp[t];else for(let a=1;a<rank;a++)lH[rank-a]+=hist[s*(m+2)+a]*comp[t];}
     else if(!(t&U)){if(!(s&V)&&(bit&V))hist[t*(m+2)+rank]+=ways[s];else if(s&V)for(let a=1;a<rank;a++)hist[t*(m+2)+a]+=hist[s*(m+2)+a];}
   }
 }
 if(kH.reduce((a,b)=>a+b,0n)!==comp[0]||lH.reduce((a,b)=>a+b,0n)!==comp[0])throw Error("hist totals");
 return {kH,lH};
}
const total=(h,t)=>h.reduce((s,c,i)=>s+c*BigInt(Math.max(i-t,0)),0n);
let pairs=0,tests=0,strict=0,fixtures=0,ratioTests=0;
function check(p,v,u){
 let {kH,lH}=rankHist(p,v,u),K=total(kH,0),L=total(lH,0);
 for(let t=0;t<p.length;t++){let d=L*total(kH,t)-K*total(lH,t);if(d<0n)throw Error(JSON.stringify({p,v,u,t}));if(d>0n)strict++;tests++}
 for(let t=1;t<p.length-1;t++){let k=kH.slice(t).reduce((a,b)=>a+b,0n),kn=kH.slice(t+1).reduce((a,b)=>a+b,0n),l=lH.slice(t).reduce((a,b)=>a+b,0n),ln=lH.slice(t+1).reduce((a,b)=>a+b,0n);if(ln*k>l*kn)throw Error(JSON.stringify({hazard:true,p,v,u,t}));ratioTests++;}pairs++;
}
function minima(p){return p.map((a,i)=>a===0?i:-1).filter(i=>i>=0)}
for(let n=2;n<=6;n++){let edges=[];for(let j=1;j<n;j++)for(let i=0;i<j;i++)edges.push([i,j]);
 for(let mask=0;mask<1<<edges.length;mask++){let p=Array(n).fill(0);edges.forEach(([i,j],k)=>{if(mask&(1<<k))p[j]|=1<<i});fixtures++;let mins=minima(p);for(let v of mins)for(let u of mins)if(v!==u)check(p,v,u);}
}
console.log("exhaustive DAGs", {fixtures,pairs,tests,strict,ratioTests});
fixtures=0;pairs=0;tests=0;strict=0;ratioTests=0;
let seed=0x9b77733c;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
for(let tr=0;tr<3500;tr++){let n=3+rnd(12),p=Array(n).fill(0),density=5+rnd(89);for(let j=1;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<density)p[j]|=1<<i;fixtures++;let mins=minima(p);if(mins.length<2)continue;let v=mins[rnd(mins.length)],u=mins[rnd(mins.length)];if(v!==u)check(p,v,u)}
console.log("random DAGs", {fixtures,pairs,tests,strict,ratioTests});
fixtures=0;pairs=0;tests=0;strict=0;ratioTests=0;seed=0x1b4435e1;
for(let tr=0;tr<20000;tr++){let n=4+rnd(11),p=Array(n).fill(0),density=rnd(45),vd=rnd(60),ud=rnd(60);for(let j=2;j<n;j++){if(rnd(100)<vd)p[j]|=1;if(rnd(100)<ud)p[j]|=2;for(let i=2;i<j;i++)if(rnd(100)<density)p[j]|=1<<i;}fixtures++;check(p,0,1)}
console.log("separate-density filters", {fixtures,pairs,tests,strict,ratioTests});
const w=[[4,1,1],[2,2,2],[2,3,2],[2,1,2],[3,4,2]];
function coeff(w,rev=false){const k=(a,b)=>rev?b:a,j=(a,b)=>rev?a:b;let K=0n,L=0n;for(let [a,b,c] of w){K+=BigInt(c*k(a,b));L+=BigInt(c*Math.max(k(a,b)-j(a,b),0))}
 return Array.from({length:6},(_,i)=>w.reduce((s,[a,b,c])=>s+BigInt(c)*(L*BigInt(Math.max(k(a,b)-i,0))-K*BigInt(Math.max(Math.max(k(a,b)-j(a,b),0)-i,0))),0n))
}
const c=coeff(w),rev=coeff(w,true);if(c[2]!==-2n||rev.some(x=>x<0n))throw Error("barrier coefficients");
console.log("abstract barrier",c.map(String),rev.map(String));

// Independent literal DFS audit of both DP histograms.
{
let seed=0x3133abcd;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
let pairs=0,extensions=0;
for(let trial=0;trial<700;trial++){let n=2+rnd(8),p=Array(n).fill(0),d=10+rnd(70);for(let j=1;j<n;j++)for(let i=0;i<j;i++)if(rnd(100)<d)p[j]|=1<<i;let mins=p.map((a,i)=>a===0?i:-1).filter(i=>i>=0);for(let v of mins)for(let u of mins){if(v===u)continue;let K=Array(n).fill(0n),L=Array(n).fill(0n),mask=(1<<v)|(1<<u);function rec(m,k,j){if(m===(1<<n)-1){K[k]++;L[Math.max(k-j,0)]++;extensions++;return}for(let i=0;i<n;i++)if(!(m&(1<<i))&&(p[i]&~m)===0){let rank=pop(m)-1;rec(m|(1<<i),k===n-1&&(p[i]&(1<<u))?rank:k,j===n-1&&(p[i]&(1<<v))?rank:j)}}rec(mask,n-1,n-1);let {kH,lH}=rankHist(p,v,u);if(K.some((x,i)=>x!==kH[i])||L.some((x,i)=>x!==lH[i]))throw Error(JSON.stringify({p,v,u}));pairs++}}
console.log({pairs,extensions})
}
