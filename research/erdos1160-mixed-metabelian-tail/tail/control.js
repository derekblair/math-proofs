'use strict';
const ok=(k,v)=>{if(!v)throw Error(k);};
const rng=n=>Array.from({length:n},(_,i)=>i);
const pow=e=>{ok('nonnegative exponent',e>=0&&Number.isSafeInteger(e));return 1n<<BigInt(e);};
const M=43;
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
const GB=rng(M+1).map(()=>Array(M+1).fill(0n));
GB[0][0]=1n;
for(let n=1;n<=M;n++)for(let k=0;k<=n;k++)GB[n][k]=GB[n-1][k]+(k?pow(n-k)*GB[n-1][k-1]:0n);
const type3=rng(M+1).map(()=>Array(M+1).fill(0n));
for(let w=3;w<=M;w++)for(let k=2;k<=w-1;k++)for(let j=1;k+j<=w;j++)for(let r=1;r<=Math.min(k,j);r++)
  type3[w][r]+=GB[w][k]*GB[w-k][j];
const transport=(w,d)=>{
 const N=new Map();
 for(let k=2;k<w;k++)for(let rho=1;k+rho<=w;rho++){
  let acc=1n;
  const cf=GB[w][k]*GB[w-k][rho], cap=pow(k*rho);
  for(let l=1;l<=Math.min(k,rho);l++){
   acc+=GB[k][l]*pow(l*rho);
   let h=acc<cap?acc:cap;
   const pen=l*(d-1)*(d-2)/2;
   const value=cf*h**BigInt(d);
   N.set(pen,(N.get(pen)||0n)+value);
  }
 }
 if(!N.size)return [0n,0];
 const z=Math.max(...N.keys());
 let t=0n;for(const [k,v] of N)t+=v*pow(z-k);
 return [t,z];
};
const trans=new Map();
const rest3=(n,p)=>{
 let U=0n;
 for(let w=3;w<=n-2;w++)for(let d=2;d<=n-w;d++){
  const typ=A[p][n-w][d]; if(!typ)continue;
  const base=d*(n-d)+w*d*(d+1)/2+3*n-12;
  if(n<=34){
   const s=w+':'+d;
   if(!trans.has(s))trans.set(s,transport(w,d));
   const [t,z]=trans.get(s);
   U+=partition[w]*typ*gl(d)*t*pow(base-z);
   continue;
  }
  const E=rng(Math.floor(w/2)).map(i=>{const k=i+1;return k*d*(w-k)-k*(d-1)*(d-2)/2+3*d;});
  const z=Math.min(...E);
  const vec=E.reduce((a,b,i)=>a+type3[w][i+1]*pow(b-z),0n);
  U+=partition[w]*typ*gl(d)*vec*pow(base+z);
 }
 return U;
};
const moreMeta=(n,p)=>{
 let U=0n;
 for(let w=3;w<=n-2;w++)for(let d=2;d<=n-w;d++){
  const typ=A[p][n-w][d]; if(!typ)continue;
  const base=d*(n-d)+w*d*(d+1)/2+3*n-16;
  const E=[];
  for(let k=2;k<w;k++)for(let c=1;c<k;c++){
    if(w-k<k-c)continue;
    E.push(k*d*(w-k)-(d-1)*c*(w-k)+c*d-k*(d-1)*(d-2)/2+w-k+1);
  }
  if(!E.length)continue;
  const z=Math.min(...E);
  const vec=E.reduce((a,b)=>a+pow(b-z),0n);
  U+=BigInt(d)*partition[w]*typ*gl(d)*vec*pow(base+z);
 }
 return U;
};
const smallDerived=(n,p)=>{
 let U=0n;
 for(let w=3;7*w<=n;w++)for(let d=2;d<=n-w;d++){
  const typ=A[p][n-w][d]; if(!typ)continue;
  const base=d*(n-d)+w*d*(d+1)/2+3*n-16+d*w*w+(w*w*w-w)/6;
  U+=typ*gl(d)*pow(base);
 }
 return U;
};
const powerSurj=(n,p)=>{
 let U=0n;
 for(let w=3;w<=n-2;w++)for(let d=2;d<=n-w;d++){
  const typ=A[p][n-w][d]; if(!typ)continue;
  const base=d*(n-d)+w*d*(d+1)/2+3*n-16+d;
  const E=[];
  for(let k=2;k<w;k++){
   const e=k*d*(w-k)+k*k-k*(d-1)*(d-2)/2;
   E.push([k,e]);
  }
  if(!E.length)continue;
  const z=Math.min(...E.map(x=>x[1]));
  const vec=E.reduce((a,[k,b])=>a+GB[w][k]*pow(b-z),0n);
  U+=BigInt(d)*partition[w]*typ*gl(d)*vec*pow(base+z);
 }
 return U;
};
const seqMemo=new Map();
// For fixed k,w,d count abstract profiles with exact maximum image exponent.
function actionSequence(w,k,d,max) {
 let a=Array(k+1).fill(0n), b=Array(k+1).fill(0n); a[0]=1n;
 const rows=rng(k+1).map(l=>{
   const S=[];
   for(let q=0;q<=k-l;q++)for(let s=q;s<=Math.min(max,l+q);s++){
    const v=GB[l][s-q]*GB[k-l][q]*pow(q*(l-s+q)+s*(w-l));
    S.push([l+q,s===max,v]);
   }
   return S;
 });
 for(let i=0;i<d;i++){
   const A=Array(k+1).fill(0n),B=Array(k+1).fill(0n);
   for(let l=0;l<=k;l++)if(a[l]||b[l])for(const [j,fin,v] of rows[l]){
    if(fin)B[j]+=(a[l]+b[l])*v;
    else{A[j]+=a[l]*v;B[j]+=b[l]*v;}
   }
   a=A;b=B;
 }
 return b[k];
}
function newMetaCoeffs(w,d){
 const x=new Map();
 const pow2=(d-1)*(d-2)/2;
 for(let k=3;k<w;k++)for(let l=2;l<k;l++){
  const key=l*pow2;
  x.set(key,(x.get(key)||0n)+GB[w][k]*actionSequence(w,k,d,l));
 }
 if(!x.size)return [0n,0];
 const z=Math.max(...x.keys());
 let a=0n;for(const [t,b] of x)a+=b*pow(z-t);
 return [a,z];
}
const metaSeq=(n,p)=>{
 let U=0n;
 for(let w=4;w<=n-2;w++)for(let d=2;d<=n-w;d++){
  const t=A[p][n-w][d];if(!t)continue;
  const k=w+':'+d;
  if(!seqMemo.has(k))seqMemo.set(k,newMetaCoeffs(w,d));
  const [a,z]=seqMemo.get(k);
  const p0=d*(n-d)+w*d*(d+1)/2+3*n-16;
  U+=partition[w]*t*gl(d)*a*pow(p0-z);
 }
 return U;
};
const cache=new Map();
const uf=(n,p)=>{
 const k=n+':'+p;
 if(!cache.has(k))cache.set(k,upper(n,p)+c3(n,p)+rest3(n,p)+moreMeta(n,p)+smallDerived(n,p)+powerSurj(n,p)+metaSeq(n,p));
 return cache.get(k);
};
const logs=[];
for(const [p,j0,s] of [[5,2,4],[7,3,5]]){
 let gap=1e6, cases=0;
 const end=p===5?16:36;
 for(let n=0;n<=end;n++){
  const L=lower(n+j0+s),U=uf(n,p)+(n?uf(n-1,p):0n);
  ok('strict joint quarter bound p='+p+' n='+n,4n*U<L);
  gap=Math.min(gap,L.toString(2).length-U.toString(2).length);cases++;
 }
 logs.push('p='+p+' fully exact finite n=0..'+end+' count: '+cases+'; minimum bit-length gap '+gap);
}
ok('analytic tail gap at167 exceeds two',16*167*167-2571*167-16704>0);
ok('log increment',169n**100n < 2n*168n**100n);
ok('tail increasing',335*8*50>857*3*50+3*144);
ok('small-d cubic charge',84*29>11*72);

const D=27*14*1029;ok('small-derived cubic absorbs larger square at 75',75*(2*14*1029-27*1029+27*14)>5*14*1029);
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
// Exact unsimplified three-swap control in D32 × C2, class four.
const eD=[0,0,0], genD=[[0,1,0],[1,0,0],[0,1,1]];
const mD=(a,b)=>[(a[0]+(a[1]?-b[0]:b[0])+16)%16,a[1]^b[1],a[2]^b[2]];
const invD=a=>[(a[1]?a[0]:(16-a[0])%16),a[1],a[2]];
const bD=(a,b)=>mD(mD(a,b),invD(mD(b,a)));
const actionD=(x,w)=>mD(mD(mD(x,w),invD(x)),invD(w));
let swapChecks=0,swapNonzero=0;
for(const [u,v,t] of perms(genD)){
 const left=actionD(t,bD(u,v));
 const right=mD(actionD(v,bD(u,t)),invD(actionD(u,bD(v,t))));
 ok('literal twisted signed swap identity',same(left,right));swapChecks++;
 if(!same(left,eD))swapNonzero++;
}
ok('higher-class, nonzero swap test',swapNonzero>0 &&
 generated(mD,eD,[actionD(genD[0],[2,0,0])])===4 &&
 generated(mD,eD,[actionD(genD[0],[4,0,0])])===2);
// Breadth examples, vector spaces over F2 (only dimensions <=10).
const rankV=A=>{
 const piv=new Map();
 for(let x of A)while(x){const k=31-Math.clz32(x);if(piv.has(k))x^=piv.get(k);else {piv.set(k,x);break;}}
 return piv.size;
};
const apply=(T,x)=>T.reduce((a,b,i)=>a^((x>>i&1)?b:0),0);
const ident=n=>rng(n).map(i=>1<<i);
const comp=(A,B)=>B.map(b=>apply(A,b));
const minusId=T=>T.map((a,i)=>a^(1<<i));
const J8=rng(8).map(i=>i%4===3?0:1<<(i+1));
const J2=comp(J8,J8),J3=comp(J8,J2),J4=comp(J8,J3);
ok('uncovered positive control class 4',rankV(J8)===6&&rankV(J2)===4&&rankV(J3)===2&&rankV(J4)===0);
const mono=rng(4).flatMap(a=>rng(4-a).map(b=>[a,b]));
const id=ident(mono.length);
const shift=(i,j)=>mono.map(([a,b])=>{
 const k=mono.findIndex(([u,v])=>u===a+i&&v===b+j);return k<0?0:1<<k;
});
const X=shift(1,0).map((x,i)=>x^id[i]);
const Y=shift(0,1).map((x,i)=>x^id[i]);
ok('commuting order four actions',same(comp(X,Y),comp(Y,X))&&same(comp(comp(X,X),comp(X,X)),id)&&same(comp(comp(Y,Y),comp(Y,Y)),id));
const W=mono.flatMap(([a,b],i)=>a+b>=1?[1<<i]:[]);
const L=mono.flatMap(([a,b],i)=>a+b>=2?[1<<i]:[]);
const D0=mono.flatMap(([a,b],i)=>a+b>=3?[1<<i]:[]);
ok('module countermodel dimensions',W.length===9&&L.length===7&&D0.length===4);
let nonSurj=0;
for(let a=0;a<4;a++)for(let b=0;b<4;b++){
 const F=minusId(comp(exp(comp,id,X,a),exp(comp,id,Y,b)));
 const rr=rankV(W.map(w=>apply(F,w)));
 ok('countermodel lacks any onto displacement',rr<L.length);nonSurj++;
}
ok('large-d regime linear coefficient',14*288/3+169*288/96+25*288/72<2*995);
ok('small-d regime cubic absorbs enlarged square',76*29>47*8);
// Independently enumerate actual subgroups in small mixed-exponent cohorts.
const sizeMask=z=>{let n=0;while(z){z&=z-1n;n++;}return n;};
const weight2=z=>{const n=Math.log2(sizeMask(z));ok('order a power of two',Number.isInteger(n));return n;};
const abelian=(E)=>{
 const P=E.map(e=>2**e),N=P.reduce((a,b)=>a*b,1);
 const M=rng(N).map(t=>P.map(p=>{const x=t%p;t=Math.floor(t/p);return x;}));
 const id=C=>{let k=0;for(let i=P.length-1;i>=0;i--)k=k*P[i]+C[i];return k;};
 const step=(a,b)=>id(M[a].map((x,i)=>(x+M[b][i])%P[i]));
 return [P,M,N,id,step];
};
let marks=0,basisCases=0;
for(const E of [[4],[3,1],[2,2],[2,1,1],[1,1,1,1]]){
 const [P,M,N,id,step]=abelian(E), K=Math.log2(N);
 const BB=rng(N).map(x=>1n<<BigInt(x));
 const sub=[1n],mem=new Set(sub);
 for(let i=0;i<sub.length;i++)for(let x=1;x<N;x++)if(!(sub[i]&BB[x])){
   let S=0n;
   for(let z=0;z<N;z++)if(sub[i]&BB[z]){
     let y=z;while(!(S&BB[y])){S|=BB[y];y=step(y,x);}
   }
   if(!mem.has(S)){mem.add(S);sub.push(S);}
 }
 for(const B of sub){
  const own=new Map(),l=weight2(B);
  for(const U of sub){
   const a=weight2(U),u=weight2(U&B),q=a-u,k=a+100*q;
   own.set(k,(own.get(k)||0)+1);
  }
  for(const [v,t] of own){
   const s=v%100,q=Math.floor(v/100),u=s-q;
   ok('actual mixed-exponent complement chart',BigInt(t)<=GB[l][u]*GB[K-l][q]*pow(q*(l-u)));
   marks++;
  }
 }
}
for(const E of [[3,1],[1,2,3],[1,1,3,4],[2,2,3]]){
 const [P,M,N,id]=abelian(E);
 for(let v=1;v<2**E.length;v++){
  const U=E.map((a,i)=>v>>i&1),h=Math.max(...E.filter((e,i)=>U[i]));
  const j=E.findIndex((e,i)=>U[i]&&e===h);
  ok('replacement respects orders',P.every((p,i)=>(P[j]*U[i])%p===0));
  const dest=M.map(C=>id(C.map((a,i)=>((i===j?0:a)+C[j]*U[i])%P[i])));
  ok('cyclic basis replacement actual bijection',new Set(dest).size===N);basisCases++;
 }
}
process.stdout.write([
 ...logs,'Rank-refined predecessor term n=0..34; grouped Gaussian n=35..36',
 'Independent weighted-partition profiles: '+familyChecks,
 ...Q.map(([n,p])=>n+' generator and Sylow check: '+p.map(a=>a.join(',')).join(' / ')),
 'Cyclic-order-4 class-three signed Hall–Witt controls: '+jacobiChecks+' ('+nonzeroChecks+' nonzero first terms)',
 'Metabelian class-four D32×C2 exact triple-swap controls: '+swapChecks+' ('+swapNonzero+' nonzero)',
 'Class-four positive single-displacement example and '+nonSurj+' no-surjection countermodel actions: PASS',
 'Literal mixed-exponent Gaussian complement cells: '+marks,
 'Literal mixed-exponent cyclic-basis changes: '+basisCases,
 'Exact receiver, strict 1/4 margin, and analytic-tail arithmetic: PASS',
].join('\n')+'\n');
