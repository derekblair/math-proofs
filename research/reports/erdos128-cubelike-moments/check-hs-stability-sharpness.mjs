import assert from 'node:assert/strict';
const mod=x=>((x%5)+5)%5;
const eq=x=>mod(x)===0;
const pm=(d,k)=>eq(d-k)||eq(d+k);
const V=Array.from({length:100},(_,i)=>[Math.floor(i/25),Math.floor(i/5)%5,i%5]);
// Hafner's Definition 2, expressed as modular predicates, not source code.
function adjacent(X,Y){
 const [i,x,y]=X,[j,u,v]=Y;
 if(i>j)return adjacent(Y,X);
 if(i===j)return x===u&&pm(y-v,1+(i&1));
 if(i===0&&j===1)return eq(y-u*x-v);
 if(i===1&&j===2)return eq(y-2*(x-u)**2-v);
 if(i===2&&j===3)return eq(y-(2*x*x+3*u*x-u*u+v));
 if(i===0&&j===3)return eq(y-(x-u)**2-v);
 if(i===0&&j===2)return pm(y-3*x*x-u*x-v,1);
 if(i===1&&j===3)return pm(y-x*x+u*x-v,2);
 throw Error("unreachable");
}
const A=V.map(x=>V.map(y=>+adjacent(x,y)));
const dot=(x,y)=>x.reduce((z,v,i)=>z+v*y[i],0);
for(let i=0;i<100;i++)for(let j=0;j<100;j++){
 assert.equal(A[i][j],A[j][i]);
 assert.equal(dot(A[i],A[j]),i===j?22:A[i][j]?0:6);
}
const C=Array.from({length:50},(_,i)=>i);
for(const i of C)assert.equal(C.reduce((a,j)=>a+A[i][j],0),7);
const ed=(I,W)=>I.reduce((s,i,k)=>s+I.slice(k+1).reduce((r,j)=>r+A[i][j]*W[i]*W[j],0),0);
assert.equal(ed(C,Array(100).fill(1)),175);
let weights=0;
for(let n=100;n<=1500;n++){
 const W=Array.from({length:100},(_,i)=>Math.floor(n/100)+(i<(n%100)?1:0));
 const size=C.reduce((s,i)=>s+W[i],0), imbalance=Math.abs(size-Math.floor(n/2));
 assert(imbalance<=100);
 const e=ed(C,W);
 assert(10000*e<=175*(n+100)**2);
 if(n%100===0) assert.equal(e,175*(n/100)**2);
 weights++;
}
// P is 50 times the orthogonal projector onto the -8 eigenspace.
const P=A.map((row,i)=>row.map((v,j)=>10*(i===j)-5*v+1));
for(let i=0;i<100;i++)for(let j=0;j<100;j++){
 assert.equal(dot(P[i],P[j]),50*P[i][j]);
 assert.equal(dot(A[i],P[j]),-8*P[i][j]);
 if(A[i][j]) assert.equal(P[i][i]+P[j][j]+2*P[i][j],14);
}
assert.equal(P.reduce((r,row,i)=>r+row[i],0),50*22);
const solutions2=[];
for(let a=0;a<=22;a++) for(let b=0;b<=22;b++)for(let c=0;c<=22;c++){
 if(a+b+c===22&&[a,b,c].every(w=>[2,-8].includes(2*w-22)))solutions2.push([a,b,c]);
}
assert.equal(solutions2.length,0);
assert.equal(Array.from({length:12},(_,a)=>a).filter(a=>[2,-8].includes(-(22-2*a))&&[2,-8].includes(22-4*a)).length,0);
assert(2n*2001n*2000n*100n < 6n*10n**16n);

const z=P.map(row=>row[0]);
assert.equal(z.reduce((a,b)=>a+b,0),0);
assert.equal(z.reduce((a,b)=>a+Math.abs(b),0),176);
assert.equal(z.reduce((a,b)=>a+b*Math.abs(b),0),-154);
for(let i=0;i<100;i++)for(let j=0;j<100;j++){
 const sum=z.reduce((s,w,k)=>s+P[i][k]*w*P[k][j],0);
 assert.equal(sum,0);
 assert.equal(P[i][j]*P[i][j],120*(i===j)+15*A[i][j]+1);
}
for(let i=0;i<100;i++)assert.equal(A[i].reduce((s,v,j)=>s+v*(j<50?1:-1),0),i<50?-8:8);
for(let m=5;m<105;m++){
 const V=z.map(w=>m+w), order=100*m;
 assert.equal(V.reduce((a,b)=>a+b,0),order);
 for(let i=0;i<100;i++)assert.equal(dot(A[i],V),22*m-8*z[i]);
 assert.equal(4*V.reduce((s,v,i)=>s+v*Math.abs(z[i]),0),704*m-616);
 assert.equal(14*1100*m,11*14*order);
 assert.equal(4*350*m,14*order);
}
console.log(JSON.stringify({firstVariationEntries:10000,degreeFixtures:10000,twoDeletionConstants:true}));
