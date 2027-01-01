'use strict';
const assert=require('node:assert/strict');
const W=Array.from({length:8},(_,i)=>[1,4,7].reduce((s,d)=>s|1<<((i+d)%8),0));
function pop(n){let r=0;for(;n;n&=n-1)r++;return r;}
const V=n=>{const a=[];for(;n;n&=n-1)a.push(31-Math.clz32(n&-n));return a;};
const WL=Array.from({length:7},()=>[]);
for(let m=0;m<256;m++){
 const ss=V(m);
 if(ss.length!==4&&ss.length!==6)continue;
 if(ss.reduce((n,i)=>n+pop(W[i]&m),0)!==(ss.length===4?8:14))continue;
 WL[ss.length].push(ss.map(i=>ss.reduce((x,j,k)=>x|((W[i]>>j&1)<<k),0)));
}
function iso(x,y){
 const order=[...x.keys()].sort((a,b)=>pop(x[b])-pop(x[a])),pred=[];
 function find(k,used){
  if(k===x.length)return true;const i=order[k];
  for(let j=0;j<y.length;j++)if(!(used>>j&1)&&pop(x[i])===pop(y[j])&&pred.every((v,h)=>(x[i]>>order[h]&1)===(y[j]>>v&1))){
   pred.push(j);if(find(k+1,used|1<<j))return true;pred.pop();
  }
  return false;
 }
 return find(0,0);
}
assert(WL[4].length&&WL[6].length);
const G=Array(9).fill(0), d=[4,4,4,2,2,2,2,2,2],full=511;
const result={degrees:0,K4free:0,edgecounts:0,charts:0};
function check(){
 result.degrees++;
 const B=G.map((a,i)=>full^(a|1<<i));
 for(let i=0;i<9;i++)for(const j of V(B[i]&~((1<<(i+1))-1))){
  const C=B[i]&B[j];if(V(C).some(k=>B[k]&C))return;
 }
 result.K4free++;
 const links=B.map((s,i)=>V(s).map(j=>V(s).reduce((a,k,t)=>a|((B[j]>>k&1)<<t),0)));
 if(links.some(l=>l.reduce((a,b)=>a+pop(b),0)!==(l.length===4?8:14)))return;
 result.edgecounts++;
 if(links.some(l=>!WL[l.length].some(t=>iso(l,t))))return;
 result.charts++;
}
function go(i){
 if(i===9){check();return;}
 const targets=Array.from({length:8-i},(_,j)=>i+1+j).filter(j=>d[j]>0);
 if(d[i]>targets.length)return;
 for(let m=0;m<1<<targets.length;m++)if(pop(m)===d[i]){
  for(const t of V(m)){const j=targets[t];d[j]--;G[i]|=1<<j;G[j]|=1<<i;}
  go(i+1);
  for(const t of V(m)){const j=targets[t];d[j]++;G[i]^=1<<j;G[j]^=1<<i;}
 }
}
go(0);
console.log(JSON.stringify(result));
