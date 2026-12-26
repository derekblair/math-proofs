'use strict';
const assert=require('node:assert/strict');
const abs=x=>x<0n?-x:x;
let seed=596244;
function rng(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n;}
const seq=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const I=n=>seq(n,i=>seq(n,j=>BigInt(i===j)));
const tr=A=>seq(A[0].length,j=>A.map(a=>a[j]));
const add=(A,B)=>A.map((a,i)=>a.map((x,j)=>x+B[i][j]));
const scale=(A,u)=>A.map(a=>a.map(x=>x*u));
const dot=(a,b)=>a.reduce((s,x,j)=>s+x*b[j],0n);
const mm=(A,B)=>{const T=tr(B);return A.map(a=>T.map(b=>dot(a,b)));};
const mv=(A,b)=>A.map(a=>dot(a,b));
const vm=(a,B)=>tr(B).map(b=>dot(a,b));
const same=(A,B)=>A.every((a,i)=>a.every((x,j)=>x===B[i][j]));
const maxabs=A=>A.flat().reduce((p,x)=>p>abs(x)?p:abs(x),0n);
function symCompanion(m) {
 const c=seq(m,()=>BigInt(rng(9)-4));
 const C=seq(m,i=>seq(m,j=>j===m-1?c[i]:BigInt(i===j+1)));
 let q=seq(m,i=>BigInt(i===0)),t=[];
 for(let k=0;k<2*m-1;k++){t.push(q[m-1]);q=mv(C,q);}
 const G=seq(m,i=>seq(m,j=>t[i+j]));
 const R=seq(m,i=>seq(m,j=>BigInt(i+j===m-1))),L=mm(G,R);
 const Li=I(m);
 for(let i=0;i<m;i++)for(let j=0;j<i;j++)for(let k=0;k<m;k++)Li[i][k]-=L[i][j]*Li[j][k];
 const Gi=mm(R,Li),B0=mm(G,C);
 assert.ok(same(mm(G,Gi),I(m)));assert.ok(same(B0,tr(B0)));
 const S=I(m),Si=I(m);if(m>1){const u=BigInt(rng(7)-3);S[0][m-1]=u;Si[0][m-1]=-u;}
 const A=mm(mm(S,Gi),tr(S)),B=mm(mm(tr(Si),B0),Si),M=mm(mm(S,C),Si);
 return {A,B,M,q:1n};
}
function stochastic(m){
 const a=seq(m,()=>BigInt(1+rng(9))),q=a.reduce((a,b)=>a+b),R=seq(m,i=>seq(m,j=>BigInt((i+j)%m===0)));
 const M=seq(m,i=>seq(m,j=>a[(j-i+m)%m]));
 return {A:R,B:mm(R,M),M,q};
}
const d=9n,h=8n,dNum=Number(d),f=seq(dNum,i=>BigInt(i<3)),b=f.map(x=>3n*x-1n),bb=dot(b,b);
const zero1=seq(dNum,()=>1n);
const exact={instances:0,letterFactors:0,transferEntries:0,words:0,positive:0,negative:0,equality:0};
for(let test=0;test<150;test++){
 const m=2+rng(6),U=seq(dNum,i=>seq(m,j=>{
  if(i===8)return 0n;let v=i&(j+1),a=0;while(v){a^=1;v&=v-1;}return a?-1n:1n;
 })),Ut=tr(U);
 assert.ok(same(mm(Ut,U),scale(I(m),h)));assert.ok(mv(Ut,zero1).every(x=>x===0n));
 const letters=seq(3,()=>test%2?stochastic(m):symCompanion(m));
 const shift=[];
 for(const {A,B,M,q} of letters){
  assert.ok(same(A,tr(A))&&same(B,tr(B))&&same(M,mm(A,B)));exact.letterFactors++;
  shift.push([mm(mm(U,A),Ut),1n],[mm(mm(U,B),Ut),q]);
 }
 const v=seq(m,()=>test%5===0?0n:BigInt(rng(11)-5)),y=mv(U,v),by=dot(b,y);
 const K=seq(dNum,i=>seq(dNum,j=>bb*(y[i]*b[j]+b[i]*y[j])-by*b[i]*b[j]));
 assert.ok(mv(K,b).every((x,i)=>x===bb*bb*y[i]));
 assert.ok(mv(K,zero1).every(x=>x===0n));
 const choose=3n+shift.reduce((x,[R])=>x+maxabs(R),0n),c=4n*d*choose;
 const e=4n*d*(1n+maxabs(K));
 // q scales only the original symmetric B factor. All encoded deviations are at most 1/(4d).
 const prefix=shift.map(([R,q])=>[R.map(a=>a.map(x=>h*c*q+d*x)),d*h*c*q]);
 const end=[K.map(a=>a.map(x=>e+d*x)),d*e];
 for(const [T,q] of [...prefix,end]){
  assert.ok(same(T,tr(T)));
  for(const row of T){assert.equal(row.reduce((x,y)=>x+y),q);
   for(const x of row){assert.ok(4n*d*x>=3n*q&&4n*d*x<=5n*q);exact.transferEntries++;}
  }
 }
 const a=seq(m,()=>BigInt(1+rng(10))),aDen=a.reduce((x,y)=>x+y);
 const rhoDen=d,a0=vm(a,Ut).map(x=>rhoDen*h*aDen+d*x),a0Den=d*rhoDen*h*aDen;
 assert.equal(a0.reduce((x,y)=>x+y),a0Den);
 assert.ok(a0.every(x=>x>0n));
 for(let w=0;w<12;w++){
  const word=seq(w,()=>rng(3));let A=a.slice(),qA=aDen,cur=a0.slice(),curDen=a0Den;
  for(const j of word){
   A=vm(A,letters[j].M);qA*=letters[j].q;
   for(const [T,q] of prefix.slice(2*j,2*j+2)){cur=vm(cur,T);curDen*=q;}
  }
  cur=vm(cur,end[0]);curDen*=end[1];exact.words++;
  const num=3n*dot(cur,f)-curDen,value=dot(A,v);
  assert.equal(num*rhoDen*e*(c**BigInt(2*w))*qA,curDen*bb*bb*value);
  if(num>0n)exact.positive++;else if(num<0n)exact.negative++;else exact.equality++;
 }
 exact.instances++;
}
console.log(exact);
