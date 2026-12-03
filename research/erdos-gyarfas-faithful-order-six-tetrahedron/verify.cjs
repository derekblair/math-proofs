'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict');
const rows=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const mod=x=>(x%6+6)%6,power=x=>x>=4&&!(x&(x-1));
function rot(a,b,k){for(let i=0;i<mod(k);i++)[a,b]=[-b,a+b];return [a,b];}
function mul([,a,b,k],[s,x,y,j]){const [u,v]=rot(x,y,k);return [s,a+u,b+v,mod(k+j)];}
function inv([s,a,b,k]){return [s,...rot(-a,-b,-k),mod(-k)];}
function eq(a,b){return a.length===b.length&&a.every((x,i)=>x===b[i]);}
function primes(n){const P=[];for(let p=2;p*p<=n;p++)if(n%p===0){P.push(p);while(n%p===0)n/=p;}if(n>1)P.push(n);return P;}
function chart(row,a){
 const X=[[0,0,0],[0,0,row.u],[1,0,row.t]],E=new Map();
 for(const [u,v,k] of [[0,1,0],[0,2,0],[2,1,1],[0,3,0],[3,1,2]]){const x=[v,...X[k]],z=inv(x);z[0]=u;E.set(u+':'+v,x);E.set(v+':'+u,z);}
 const walk=(u,vs)=>{const P=[u];for(const v of vs){const e=E.get(u[0]+':'+v);assert(e);u=mul(u,e);P.push(u);}return P;};
 const D=a.C.length;assert(power(D)&&a.P.length===D+1&&a.C[a.s]===a.P[0]&&a.C[a.j]===a.P[D]);
 const C=walk([a.C[0],0,0,0],[...a.C.slice(1),a.C[0]]);assert(eq(C.pop(),C[0]));
 const P=walk(C[a.s],a.P.slice(1)),h=mul(P[D],inv(C[a.j])),Y=C.map(x=>mul(h,x));assert(eq(Y[a.j],P[D]));
 const A=[...C,...P.slice(1,D),...Y],K=new Set(A.map(x=>x.join(',')));assert.equal(K.size,A.length);
 const bad=new Set();for(let i=0;i<A.length;i++)for(let j=0;j<i;j++)if(A[i][0]===A[j][0]&&A[i][3]===A[j][3]){
  const x=A[i][1]-A[j][1],y=A[i][2]-A[j][2],n=x*x+x*y+y*y;assert(Number.isSafeInteger(n)&&n>0);for(const p of primes(n))if(p!==2&&p!==3)bad.add(p);}
 return {bad,phases:A.length};
}
const K=new Set();let n=0,phases=0;for(const row of rows){const k=row.u+':'+row.t;assert(!K.has(k)&&row.charts.length);K.add(k);let r=null;
 for(const c of row.charts){const a=chart(row,c);r=r===null?[...a.bad]:r.filter(p=>a.bad.has(p));n++;phases+=a.phases;}
 assert.deepEqual(r,[]);}
const full=[...Array.from({length:6},(_,i)=>'1:'+i),'2:3','3:2','3:4'];assert.deepEqual([...K].sort(),full.sort());
console.log(JSON.stringify({rows:K.size,charts:n,phases}));
