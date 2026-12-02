import assert from 'node:assert/strict';
const dot=(x,y)=>x.reduce((z,v,i)=>z+v*y[i],0n);
const app=(A,x)=>A.map(r=>dot(r,x));
const plus=(x,y,k)=>x.map((v,i)=>v+k*y[i]);
const sf=(x,s)=>x.map(v=>s*v);
let fixtures=0,orderedEdges=0;
function test(n,adj,spectrum) {
 const N=BigInt(n), A=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(+adj(i,j))));
 const d=A[0].reduce((x,y)=>x+y,0n);
 let edge=0n;
 for(let x=0;x<n;x++)for(let y=0;y<n;y++)if(A[x][y]){
   orderedEdges++;
   const v=plus(A[x],A[y],-1n);
   const w=plus(sf(app(A,v),50n),v,-N);
   const U0=sf(w,50n*N), U3=plus(sf(app(A,w),50n),w,4n*N);
   const Q=u=>plus(sf(app(A,u),50n),u,50n*d-7n*N);
   edge+=dot(U0,Q(U0))+dot(U3,Q(U3));
 }
 const eig=spectrum.reduce((acc,[tn,mn])=>{
   const t=BigInt(tn), mult=BigInt(mn);
   const p0=50n*N*(50n*t-N),p3=(50n*t+4n*N)*(50n*t-N);
   return acc+mult*2n*(d-t)*t*t*(p0*p0+p3*p3)*(50n*(d+t)-7n*N);
 },0n);
 assert.equal(edge,eig);
 assert.equal(spectrum.reduce((z,[t,m])=>z+t*t*m,0),Number(N*d));
 assert.equal(spectrum.reduce((z,[t,m])=>z+t*t*t*m,0),0);
 fixtures++;
}
for(let k=1;k<=6;k++){
 test(2*k,(x,y)=>(x<k)!==(y<k),[[k,1],[-k,1],[0,2*k-2]]);
 const pairs=Array.from({length:32},(_,m)=>m).filter(m=>m.toString(2).replaceAll('0','').length===2);
 test(10*k,(x,y)=>!(pairs[Math.floor(x/k)]&pairs[Math.floor(y/k)]),[[3*k,1],[k,5],[-2*k,4],[0,10*(k-1)]]);
 if(k<4)test(16*k,(x,y)=>[1,2,4,8,15].includes(Math.floor(x/k)^Math.floor(y/k)),[[5*k,1],[k,10],[-3*k,5],[0,16*(k-1)]]);
}
// Scale all eigenvalues by 100. For alpha=22/100 or 37/100,
// p+q weighted square mass and weighted cube mass determine p,q.
for(const [a,pNum,pDen,qNum,qDen] of [[22,77,1,22,1],[37,148,5,481,115]]){
 const r=2,s=14-a;
 assert.equal((a-r)*(a-s),-100*(r+s));
 assert.equal(a*a*pDen*qDen+r*r*pNum*qDen+s*s*qNum*pDen,100*a*pDen*qDen);
 assert.equal(a*a*a*pDen*qDen+r*r*r*pNum*qDen+s*s*s*qNum*pDen,0);
}
assert(100n*13n**2n>100n**2n*1n); // (.13)^2 > .01*(1-.13), even without denominator.
console.log(JSON.stringify({fixtures,orderedEdges}));
