'use strict';
const ok=(k,v)=>{if(!v)throw Error(k);};
const rng=n=>Array.from({length:n},(_,i)=>i);
const pow=e=>{ok('nonnegative exponent',e>=0&&Number.isSafeInteger(e));return 1n<<BigInt(e);};
const M=70;
const gl=d=>{let x=1n;for(let i=0;i<d;i++)x*=pow(d)-pow(i);return x;};
const inject=(p,q)=>{let x=1n;for(let i=0;i<q;i++)x*=pow(p)-pow(i);return x;};
const lower=m=>{
 let L=1n;
 for(let d=0;d<=m;d++){
  const w=m-d,b=d*(d+1)/2;
  if(b<w)continue;
  const den=gl(d)*gl(w),v=(inject(b,w)+den-1n)/den;
  if(v>L)L=v;
 }
 return L;
};
const types=(p,k)=>{const b=Math.floor(k/(p===5?4:3));return BigInt(p===5?b+1:(b+1)*(b+2)/2);};
function weighted(p){
 let A=rng(M+1).map(()=>Array(M+1).fill(0n));A[0][0]=1n;
 for(let e=1;e<=M;e++){
  const B=A.map(row=>row.slice());
  for(let u=0;u<=M;u++)for(let d=0;d<=u;d++)if(A[u][d])
    for(let k=1;u+e*k<=M;k++)B[u+e*k][d+k]+=A[u][d]*types(p,k);
  A=B;
 }
 return A;
}
const A={5:weighted(5),7:weighted(7)};
const partition=Array(M+1).fill(0n);partition[0]=1n;
for(let e=1;e<=M;e++)for(let n=e;n<=M;n++)partition[n]+=partition[n-e];
// Independent unsorted-multiplicity recursion, compared on all small profiles.
let familyChecks=0;
for(const p of [5,7])for(let n=0;n<=16;n++){
 const own=Array(n+1).fill(0n);
 function part(e,r,d,t){
  if(!r){own[d]+=t;return;}
  if(e>r)return;
  for(let k=0;k*e<=r;k++)part(e+1,r-k*e,d+k,t*types(p,k));
 }
 part(1,n,0,1n);
 ok('weighted partition recurrence',own.every((t,d)=>t===A[p][n][d]));familyChecks++;
}
const upper=(n,p)=>{
 let U=0n;
 for(let w=0;w<=n;w++)for(let d=0;d<=n-w;d++){
  if(w&&(n<3||d<2))continue;
  U+=partition[w]*A[p][n-w][d]*gl(d)*pow(d*(n-d)+w*d*(d+1)/2+3*n-(w?8:0));
 }
 return U;
};
const c3=(n,p)=>{
 let U=0n;
 for(let w=2;w<=n-2;w++)for(let d=2;d<=n-w;d++){
  const typ=A[p][n-w][d]; if(!typ)continue;
  const base=d*(n-d)+w*d*(d+1)/2+3*n-12;
  const E=rng(w-1).map(i=>{const k=i+1;return k*d*(w-k)-k*(d-1)*(d-2)/2+w-k+1;});
  const z=Math.min(...E);
  const vec=E.reduce((a,b)=>a+pow(b-z),0n);
  U+=BigInt(d)*partition[w]*typ*gl(d)*vec*pow(base+z);
 }
 return U;
};
const cache=new Map();
const uf=(n,p)=>{
 const k=n+':'+p;
 if(!cache.has(k))cache.set(k,upper(n,p)+c3(n,p));
 return cache.get(k);
};
const logs=[];
for(const [p,j0,s] of [[5,2,4],[7,3,5]]){
 let gap=1e6, cases=0;
 for(let n=0;n<=65;n++){
  const L=lower(n+j0+s),U=uf(n,p)+(n?uf(n-1,p):0n);
  ok('strict quarter bound',4n*U<L);
  gap=Math.min(gap,L.toString(2).length-U.toString(2).length);cases++;
 }
 logs.push('p='+p+' fully exact finite n=0..65 count: '+cases+'; minimum bit-length gap '+gap);
}
ok('tail margin',16*65*65-1019*65-144*7>288);
ok('tail increasing integer difference',16*(2*65+1)>1019);
// Literal quotient generators and Sylow controls, not a classification computation.
const perms=A=>A.length===0?[[]]:A.flatMap(a=>perms(A.filter(b=>b!==a)).map(T=>[a,...T]));
const permMul=(a,b)=>b.map(i=>a[i]);
const parity=a=>rng(a.length).reduce((n,i)=>n+rng(i).filter(j=>a[j]>a[i]).length,0)%2;
const cyc=(n,a)=>{const P=rng(n);for(let i=0;i<a.length;i++)P[a[i]]=a[(i+1)%a.length];return P;};
const q=x=>(x%7+7)%7;
const inv=x=>rng(7).find(i=>q(i*x)===1);
const norm=A=>A.map(a=>q(a*inv(A.find(x=>q(x)))));
const mm=(a,b)=>norm([a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]]);
const det=a=>q(a[0]*a[3]-a[1]*a[2]);
const PG=[];
for(let i=0;i<7**4;i++){
 const a=rng(4).map(j=>Math.floor(i/(7**j))%7);
 if(det(a)&&a.find(Boolean)===1)PG.push(a);
}
const same=(a,b)=>a.join(',')===b.join(',');
function exp(mul,one,a,k){let b=one;while(k-->0)b=mul(b,a);return b;}
function generated(mul,one,gens){
 const Q=[one],mem=new Set([one.join(',')]);
 for(let i=0;i<Q.length;i++)for(const g of gens){const v=mul(Q[i],g),k=v.join(',');if(!mem.has(k)){Q.push(v);mem.add(k);}}
 return Q.length;
}
function verify(N,p,j,all,x,y,mul,one){
 ok('quotient order',N===all.length);
 ok('primitive odd generator',!same(x,one)&&same(exp(mul,one,x,p),one));
 ok('generating tuple',generated(mul,one,[x,y])===N);
 const l=2**(j-1);
 for(const a of all)if(same(exp(mul,one,a,l),one)&&!same(exp(mul,one,a,l/2),one))
 for(const b of all)if(!same(b,one)&&same(mul(b,b),one)&&same(mul(b,mul(a,b)),exp(mul,one,a,l-1)))
 if(generated(mul,one,[a,b])===2*l)return [a,b];
 throw Error('no Sylow witness');
}
const S=perms(rng(5));
const qm=rng(5),qone=[1,0,0,1];
const P=PG.filter(a=>[1,2,4].includes(det(a)));
const Q=[
 ['A5',verify(60,5,2,S.filter(a=>parity(a)===0),cyc(5,[0,1,2,3,4]),cyc(5,[0,1,2]),permMul,qm)],
 ['S5',verify(120,5,3,S,cyc(5,[0,1,2,3,4]),cyc(5,[0,1]),permMul,qm)],
 ['PSL2(7)',verify(168,7,3,P,[1,1,0,1],[0,1,6,0],mm,qone)],
 ['PGL2(7)',verify(336,7,4,PG,[1,1,0,1],[0,1,1,0],mm,qone)]
];
// Signed class-three control on UT4(Z/4), where gamma3 is cyclic of order 4.
const I4=rng(16).map(k=>k%5===0?1:0);
const mod4=x=>(x%4+4)%4;
const m4=(a,b)=>rng(16).map(k=>mod4(rng(4).reduce((u,j)=>u+a[(k>>2)*4+j]*b[j*4+(k&3)],0)));
const inverse=a=>{let b=I4;for(let q=0;q<64;q++){if(same(m4(a,b),I4))return b;b=m4(b,a);}throw Error('UT inverse');};
const comm=(a,b)=>m4(m4(m4(inverse(a),inverse(b)),a),b);
const unit=(i,j,v)=>{const A=I4.slice();A[i*4+j]=v;return A;};
const Generators=[unit(0,1,1),unit(1,2,1),unit(2,3,1)];
let jacobiChecks=0,nonzeroChecks=0;
for(const [a,b,c] of perms(Generators)){
 const t=comm(comm(a,b),c),u=comm(comm(b,c),a),v=comm(comm(c,a),b);
 ok('literal signed Jacobi',same(m4(m4(t,u),v),I4));jacobiChecks++;
 if(!same(t,I4))nonzeroChecks++;
}
ok('nontrivial cyclic third layer control',nonzeroChecks===4 &&
   generated(m4,I4,[comm(unit(1,3,1),Generators[0])])===4);
process.stdout.write([
 ...logs,'Independent weighted-partition profiles: '+familyChecks,
 ...Q.map(([n,p])=>n+' generator and Sylow check: '+p.map(a=>a.join(',')).join(' / ')),
 'Cyclic-order-4 class-three signed Hall–Witt controls: '+jacobiChecks+' ('+nonzeroChecks+' nonzero first terms)',
 'Exact receiver, strict 1/4 margin, and analytic-tail arithmetic: PASS',
].join('\n')+'\n');
