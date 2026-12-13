'use strict';
const assert=require('node:assert/strict');
function close(a){a=a.slice();for(let j=0;j<a.length;j++)for(let i=0;i<a.length;i++)if(a[i]>>j&1)a[i]|=a[j];return a}
function spine(L,P,S) {
 L=L.map(BigInt);
 const h=S.length,C=L.map((_,i)=>i).filter(i=>!S.includes(i)).sort((i,j)=>P[j]>>i&1?-1:1);
 const V=[],J=[];
 for(let i of C) {
  const pred=S.reduce((m,s,j)=>m|((P[i]>>s&1)<<j),0), succ=S.reduce((m,s,j)=>m|((P[s]>>i&1)<<j),0);
  if(J.length&&J.at(-1).pred===pred&&J.at(-1).succ===succ)J.at(-1).len+=L[i];
  else J.push({pred,succ,len:L[i]});
 }
 const req=S.map(s=>S.reduce((m,r,j)=>m|((P[s]>>r&1)<<j),0));
 const W=S.reduce((a,i)=>a*(Number(L[i])+1),1), H=S.reduce((a,i)=>a+Number(L[i]),0), str=[];
 for(let i=0,a=1;i<h;i++){str.push(a);a*=Number(L[S[i]])+1;}
 for(let x=0;x<W;x++){
  const m=S.reduce((m,s,i)=>m|((Math.floor(x/str[i])%(Number(L[s])+1)===Number(L[s])?1:0)<<i),0);
  V.push(m);
 }
 const zero=()=>Array(W).fill(0n);
 function edges(x,unavail,f){for(let i=0;i<h;i++)if(!((unavail|V[x])>>i&1)&&(V[x]&req[i])===req[i])f(x+str[i]);}
 function step(v,unavail){let w=zero();for(let x=0;x<W;x++)if(v[x]) edges(x,unavail,y=>w[y]+=v[x]);return w;}
 function closev(v,unavail){v=v.slice();for(let x=0;x<W;x++)if(v[x])edges(x,unavail,y=>v[y]+=v[x]);return v;}
 let v=zero();v[0]=1n;
 for(let i=0;i<J.length;i++){
  const {pred,len}=J[i];
  const unavail=J.slice(i).reduce((m,a)=>m|a.succ,0);
  v=closev(v,unavail).map((x,j)=>(V[j]&pred)===pred?x:0n);
  if(len>1n){let w=v.slice(),u=v,f=1n;for(let j=1;j<=H;j++){u=step(u,unavail);f=f*(len+BigInt(j)-2n)/BigInt(j);for(let x=0;x<W;x++)w[x]+=f*u[x];}v=w;}
 }
 return closev(v,0)[W-1];
}
function brute(a,pred){let c=a.map(()=>0),M=new Map;
 function F(){let key=c.join(',');if(M.has(key))return M.get(key);
 let s=0n,d=true;for(let i=0;i<a.length;i++)if(c[i]<a[i]){d=false;if(c.every((x,j)=>!(pred[i]>>j&1)||x===a[j])){c[i]++;s+=F();c[i]--;}}if(d)s=1n;M.set(key,s);return s;}
 return F();
}
let seed=1510,rand=(m)=>(((seed=Math.imul(seed,1664525)+1013904223)|0)>>>8)%m;let tests=0;
for(let z=0;z<600;z++){
 const q=1+rand(7),Q=close(Array.from({length:q},(_,i)=>rand(1<<i))),L=Array.from({length:q},()=>1+rand(3)), C=[];
 for(let i=0;i<q;i++)if(C.every(j=>Q[i]>>j&1)&&rand(2))C.push(i);
 const S=L.map((_,i)=>i).filter(i=>!C.includes(i));if(S.length>5)continue;
 assert.equal(spine(L,Q,S),brute(L,Q));tests++;
}
const L=10n**100n+729n;
assert.equal(spine([L,3,1],[0,0,2],[1]),(L+3n)*(L+2n)*(L+1n)/6n);
assert.equal(spine([L,3,1],[0,0,0],[1,2]),(L+4n)*(L+3n)*(L+2n)*(L+1n)/6n);
assert.equal(spine([L,3,L],[0,1,3],[1]),1n);
console.log(JSON.stringify({literal:tests,huge:3}));
