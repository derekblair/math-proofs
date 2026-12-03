'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict');
const data=JSON.parse(fs.readFileSync(process.argv[2],'utf8')),base=[[0,1,0],[0,2,0],[2,1,1],[0,3,0],[3,1,2]],phi=[1,0,0,0];
const key=x=>[x[0],...x[1],x[2]].join(','),mod=x=>(x%8+8)%8;
function ring(p=null,f=phi){
 const m=x=>p===null?x:(x%p+p)%p;
 const add=(a,b)=>a.map((x,i)=>m(x+b[i]));
 function rot(a,k){let b=a.slice();for(let j=0;j<mod(k);j++){const v=b.at(-1);b=f.map((c,i)=>m((b[i-1]??0)-v*c));}return b;}
 return {rot,add,neg:a=>a.map(x=>m(-x)),zero:Array(f.length).fill(0)};
}
function check(chart){
 const {n,t,branch,interiors,p=null,poly}=chart,R=ring(p,poly??phi),mul=([,a,s],[v,b,k])=>[v,R.add(a,R.rot(b,s)),mod(s+k)],inv=([v,a,k])=>[v,R.rot(R.neg(a),-k),mod(-k)];
 assert(Number.isInteger(t)&&t>=0&&t<8&&[2,4,8,16,32].includes(n));assert.equal(branch.length,4);assert.equal(interiors.length,6);
 const u=R.zero.slice();u[0]=1;const G=[[0,R.zero,0],[0,R.zero,1],[0,u,t]],E=new Map();
 for(const [a,b,k] of base){const q=G[k].slice();q[0]=b;E.set(a+':'+b,q);const z=inv(q);z[0]=a;E.set(b+':'+a,z);}
 const all=[...branch,...interiors.flat()];assert(branch.every(x=>x[0]<=1));
 for(const [v,a,k] of all){assert(Number.isInteger(v)&&v>=0&&v<4&&Number.isInteger(k)&&k>=0&&k<8&&a.length===R.zero.length&&a.every(x=>Number.isSafeInteger(x)&&(p===null||(x>=0&&x<p))));}
 assert.equal(new Set(all.map(key)).size,all.length);
 let b=0;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
  const I=interiors[b++];assert.equal(I.length,n-1);const P=[branch[i],...I,branch[j]];
  for(let l=1;l<P.length;l++){const u=P[l-1],v=P[l],x=E.get(u[0]+':'+v[0]);assert(x&&key(mul(u,x))===key(v));}
 }
 return all;
}
function primes(n){const A=[];for(let p=2;p*p<=n;p++)if(n%p===0){if(p!==2)A.push(p);while(n%p===0)n/=p;}if(n>2)A.push(n);return A;}
function norm(a){const {rot}=ring(),M=a.map((_,i)=>rot(a,i).map(BigInt));let d=1n;
 for(let i=0;i<3;i++){let j=i;while(j<4&&M[j][i]===0n)j++;if(j===4)return 0;if(j!==i)[M[j],M[i]]=[M[i],M[j]];
  const x=M[i][i];for(let j=i+1;j<4;j++)for(let k=i+1;k<4;k++){const v=M[j][k]*x-M[j][i]*M[i][k];assert.equal(v%d,0n);M[j][k]=v/d;}d=x;}
 const n=Number(M[3][3]<0n?-M[3][3]:M[3][3]);assert(Number.isSafeInteger(n));return n;
}
function fct(p){
 const F=p===3?[[2,1],[2,2]]:p===5?[[2,0],[3,0]]:Array.from({length:p-1},(_,i)=>i+1).filter(x=>BigInt(x)**4n%BigInt(p)===BigInt(p-1)).map(x=>[(p-x)%p]);
 let C=[1];for(const P of F){if(P.length===2)for(let i=0;i<p;i++)assert.notEqual((i*i+P[1]*i+P[0])%p,0);else assert.equal(P.length,1);
  const B=[...P,1],D=Array(C.length+B.length-1).fill(0);for(let i=0;i<C.length;i++)for(let j=0;j<B.length;j++)D[i+j]=(D[i+j]+C[i]*B[j])%p;C=D;}
 assert.deepEqual(C,phi.concat(1));return F;
}
function reduce(a,f,p){const b=a.slice(),m=f.length;for(let i=b.length-1;i>=m;i--){for(let j=0;j<m;j++)b[i-m+j]=(b[i-m+j]-b[i]*f[j])%p;b[i]=0;}return b.slice(0,m).map(x=>(x%p+p)%p);}
const lookup=new Set();let finite=0;
for(const c of data.finite){const s=[c.t,c.p,c.poly].join(':');assert(!lookup.has(s));lookup.add(s);check(c);finite++;}
const ts=new Set();let norms=0,needed=0;
for(const c of data.integral){assert(!ts.has(c.t));ts.add(c.t);const P=check(c);assert.equal(c.n,16);const B=new Set();
 for(let i=0;i<P.length;i++)for(let j=0;j<i;j++)if(P[i][0]===P[j][0]&&P[i][2]===P[j][2]){const a=P[i][1].map((x,k)=>x-P[j][1][k]),z=norm(a);assert(z>0);norms++;for(const v of primes(z))B.add(v);}
 for(const p of B){assert([3,5,17].includes(p));for(const f of fct(p)){
  const rec=new Set(P.map(([v,a,k])=>[v,...reduce(a,f,p),k].join(',')));if(rec.size===P.length)continue;
  assert(lookup.has([c.t,p,f].join(':')));needed++;
 }}
}
assert.deepEqual([...ts].sort((a,b)=>a-b),[0,1,2,3,4,5,6,7]);assert.equal(finite,needed);
console.log(JSON.stringify({integral:ts.size,finite,norms,shorterFinite:data.finite.filter(c=>c.n===8).length}));
