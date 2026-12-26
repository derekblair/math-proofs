"use strict";
function screen(n){let opts=Array.from({length:n-1},(_,i)=>{let a=Array.from({length:n},(_,j)=>j).filter(j=>j<i||j>i+1);return Array.from({length:1<<a.length},(_,m)=>a.filter((_,i)=>m>>i&1)).filter(v=>v.length>=2)}),P=[],left=[],calls=Array(n).fill(0),rest=Array(n).fill(0);function le(A,i,j){return i===j||!!(A[i]>>j&1)}function go(B,T){let z=P.length;calls[z]++;for(let i=0;i<z;i++)for(let j of P[i])if(j<i?le(T,j,i):le(B,i+1,j)){rest[z]++;return}let M=B.map((_,i)=>{let s=0;for(let j=i;j<n;j++)if(le(B,i,j))s|=(1<<j)|T[j];return s});for(let i=0;i<z;i++)for(let k=0;k<n-1;k++)if(k!==i&&P[i].every(j=>j<i?le(T,j,k)&&le(M,k+1,i):le(B,k+1,j)&&le(M,i+1,k)))return;
if(z===n-1){left.push(P.slice());return}for(let b of opts[z]){let Q=B.slice(),U=T.slice();for(let j of b)if(j<z)Q[j]|=1<<(z+1);else U[z]|=1<<j;for(let A of [Q,U])for(let i=n-1;i>=0;i--)for(let j=i+1;j<n;j++)if(A[i]>>j&1)A[i]|=A[j];P.push(b);go(Q,U);P.pop()}}go(Array(n).fill(0),Array(n).fill(0));return {n,calls,rest,left}}
function endpointOK(p,B,T, n){
const close=A=>{for(let i=A.length-1;i>=0;i--)for(let j=i+1;j<A.length;j++)if(A[i]>>j&1)A[i]|=A[j];},le=(A,x,y)=>x===y||!!(A[x]>>y&1);
close(B);close(T);for(let i=0;i<n-1;i++)for(let j of p[i])if(j<i?le(T,j,i):le(B,i+1,j))return false;
let A=Array(2*n).fill(0);for(let i=0;i<n;i++){A[2*i]|=1<<(2*i+1);for(let j=i+1;j<n;j++){if(B[i]>>j&1)A[2*i]|=1<<(2*j);if(T[i]>>j&1)A[2*i+1]|=1<<(2*j+1);}}close(A);
for(let i=0;i<n-1;i++)for(let x=0;x<2*n;x++)for(let y=x+1;y<2*n;y++){if((x>>1)===(y>>1))continue;if(p[i].every(j=>j<i ? le(A,y,2*i+1)&&le(A,2*j+1,x) : le(A,y,2*j)&&le(A,2*(i+1),x)))return false;}return true;
}
function refine(P,n){let endpointPairs=0,remaining=0,branches=0,unused={};
for(let p of P){let B=Array(n).fill(0),T=B.slice();for(let i=0;i<n-1;i++)for(let j of p[i])if(j<i)B[j]|=1<<(i+1);else T[i]|=1<<j;
if(!endpointOK(p,B.slice(),T.slice(),n))continue;endpointPairs++;
let z=Array.from({length:n-2},(_,j)=>j+1).filter(j=>!p.some(x=>x.includes(j))),V=0;
for(let m=0;m<1<<z.length;m++){let U=B.slice(),W=T.slice();for(let i=0;i<z.length;i++){let j=z[i];if(m>>i&1)W[j-1]|=1<<j;else U[j]|=1<<(j+1);}if(endpointOK(p,U,W,n))V++;}
if(V){remaining++;branches+=V;unused[z.length]=(unused[z.length]??0)+1;}}
return {endpointPairs,remaining,branches,unused};}
let s=screen(6),t=screen(7),r=refine(t.left,7);if(s.left.length!==6||t.left.length!==4468||r.endpointPairs!==3108||r.remaining!==1906||r.branches!==1931)throw Error("unexpected");
console.log(JSON.stringify({six:s.left.length,seven:t.left.length,visited:t.calls,...r}));