"use strict";
console.log(JSON.stringify((()=>{
function bin(n,k){let v=1;for(let i=1;i<=k;i++)v=v*(n-i+1)/i;return Math.round(v)}
let stats={posets:0,bridges:0,full:0,sharp:0};
for(let n=2;n<=6;n++){let pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);let seen=new Set,F=(1<<n)-1;for(let m=0;m<1<<pairs.length;m++){let R=Array(n).fill(0);for(let k=0;k<pairs.length;k++)if(m>>k&1)R[pairs[k][0]]|=1<<pairs[k][1];for(let i=n-1;i>=0;i--)for(let j=i+1;j<n;j++)if(R[i]>>j&1)R[i]|=R[j];let key=R.join();if(seen.has(key))continue;seen.add(key);let P=R.map((_,i)=>R.reduce((a,r,j)=>a|((r>>i&1)<<j),0)),D=Math.max(...R.map((r,i)=>n-1-(r|P[i]).toString(2).replace(/0/g,"").length));if(!D||D>3)continue;stats.posets++;let E=[];function gen(I,L){if(I===F){E.push(L.slice());return}for(let i=0;i<n;i++)if(!(I>>i&1)&&!(P[i]&~I)){L.push(I|1<<i);gen(I|1<<i,L);L.pop();}}gen(0,[0]);
for(let t=0;t+D<=n;t++)for(let b=t+D;b<=n;b++){if(b!==n&&t+2*D>b)continue;let M=new Map;for(let L of E){let key=L[t]+":"+L[b],X=M.get(key)??[0,0];X[0]++;X[1]+=+(L[t+D]===(1<<(t+D))-1);M.set(key,X);}
for(let [all,hit] of M.values()){stats[b===n?"full":"bridges"]++;if(hit*bin(2*D,D)<all)throw Error(JSON.stringify({R,D,t,b,all,hit}));if(hit*bin(2*D,D)===all)stats.sharp++;}}}}
let f=[1n,1n];while(f.length<=80)f.push(f.at(-1)+f.at(-2));let d=f[39]**2n*f[40]-f[19]**2n*f[80],x=f[80]*f[40];if((d<0n?-d:d)*6n**8n>2n*5n**8n*x)throw Error("fibonacci bound");return stats;
})()));