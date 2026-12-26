'use strict';
const assert=require('node:assert/strict');
const A=(n,d=1n)=>[BigInt(n),BigInt(d)];
const add=([a,b],[c,d])=>[a*d+b*c,b*d];
const mul=([a,b],[c,d])=>[a*c,b*d];
const sub=([a,b],[c,d])=>[a*d-b*c,b*d];
const lt=([a,b],[c,d])=>a*d<b*c;
function E(m,c,b,k=m) {
  let power=A(1), survival=A(1), H=A(0);
  for(let j=1;j<=Math.min(k,m);j++){
    survival=mul(survival,A(m-j+1,m+c-j+1));
    H=add(H,mul(power,survival)); power=mul(power,b);
  }
  return sub(A(1),mul(sub(A(1),b),H));
}
let checked=0, exceptions=[];
for(let m=2;m<50;m++)for(let c=1;c<=m;c++){
  if(100*m<=59*(m+c)||100*m>=72*(m+c))continue;
  const b=A(36*(m+c),100*m);
  if(!lt(add(mul(A(2),E(m,c,b)),E(m-1,c,b)),A(2)))exceptions.push([m,c]);
  checked++;
}
assert.deepEqual(exceptions,[[3,2]]);
// Independently count full extensions of the explicit 106-vertex fixture.
const L=[12,7,7], U=[26,27,26], sep=[0,L[0]], pivot=[1,L[1]];
const n=[L[0]+1+U[0],L[1]+U[1],L[2]+U[2]], need=n.map((k,i)=>Array.from({length:k},(_,j)=>[0,0,0]));
const addEdge=([u,i],[v,j])=>need[v][j][u]=Math.max(need[v][j][u],i+1);
for(let u=1;u<3;u++)addEdge([u,L[u]-1],sep);
addEdge([0,L[0]-2],pivot);addEdge([2,L[2]-1],pivot);
for(const v of [[1,L[1]+1],[2,L[2]]])addEdge(sep,v);
const obs=[
 [sep,pivot],[pivot,[0,L[0]+1]],[pivot,[2,L[2]]],
 [[1,L[1]-1],[0,L[0]-1]],[[2,L[2]-1],[0,L[0]-1]],
 [[0,L[0]+1],[2,L[2]]]
];
const key=([x,y,z])=>((n[1]+1)*x+y)*(n[2]+1)+z;
const memo=new Map();
function dp(p){
  const q=key(p); if(memo.has(q))return memo.get(q);
  if(p.every((x,i)=>x===n[i]))return Array(1+obs.length).fill(1n);
  const total=Array(1+obs.length).fill(0n);
  for(let i=0;i<3;i++)if(p[i]<n[i]&&need[i][p[i]].every((v,j)=>v<=p[j])){
    const pp=p.slice();pp[i]++;
    const f=dp(pp);total[0]+=f[0];
    obs.forEach(([[u,h],[v,j]],k)=>{
      if(i===v&&p[i]===j){if(p[u]>h)total[k+1]+=f[0];}
      else total[k+1]+=f[k+1];
    });
  }
  memo.set(q,total);return total;
}
// A condition counted at its right endpoint has zero residual count after all vertices.
memo.set(key(n),[1n,...Array(obs.length).fill(0n)]);
const [z,...s]=dp([0,0,0]);assert(z>0n);
assert(s.slice(0,5).every(x=>3n*x>2n*z));
assert.equal(s[0]*1540n,1027n*z);
assert.equal((z-s[1])*1540n*53n,1027n*26n*z);
assert.equal(s[1],s[2]);assert.equal(s[3],s[4]);
assert.equal((z-s[3])*1540n*19n,1378n*7n*z);
assert.equal(2n*s[5],z);
console.log({checked,exceptions,states:memo.size,extensions:String(z), counts:s.map(String)});
