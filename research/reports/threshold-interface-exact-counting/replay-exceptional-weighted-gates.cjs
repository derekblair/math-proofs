
"use strict";
const ck=(x,m)=>{if(!x)throw Error(m);};
const divmod=(v,q)=>(v%q+q)%q;
const sq=(n)=>Math.floor(Math.log2(n))+1;
let seed=7236;
const rnd=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>10)%k;};
const dot=(a,x)=>a[0]+x.reduce((s,v,i)=>s+a[i+1]*v,0);
const mask=(x,n)=>Array.from({length:n},(_,i)=>(x>>i)&1);
function options(a){
 const A=a.length,L=Math.ceil(Math.log2(a.reduce((s,v)=>s+Math.abs(v),0)+1))+1, ans=[];
 for(let b=0;b<2;b++){
  let w=b?a:a.map((t,i)=>-t-(i===0?1:0));
  for(let j=0;j<=L;j++){
   const f=w.map(t=>Math.floor(t/2**j));
   for(let u=0;u<=A;u++){
    const e=f.slice();e[0]-=u;
    if(j===0){ans.push([b,e]);continue;}
    const R=1+e.reduce((s,v)=>s+Math.abs(v),0);
    for(let v=A+1;v<=3*A;v++)ans.push([b,e.map((z,i)=>z+R*(Math.floor(w[i]/2**(j-1))-(i===0?v:0)))]);
   }
  }
 }
 return ans;
}
const primes=[3,5,7];
let histChecks=0, falsePaths=0,dependent=0, circuitCases=0,interpolation=0,unitChecks=0,supportCases=0,weightClassCases=0;
for(let t=0;t<24;t++){
 const A=[Array.from({length:3},()=>rnd(19)-9),Array.from({length:3},()=>rnd(19)-9)], O=A.map(options);
 const M=O.map(Og=>{
   let m=0;
   for(let x=0;x<4;x++){
    const b=mask(x,2);
    const one=Og.filter(([z,a])=>dot(a,b)===0);
    ck(one.length===1,"grade disjointness");
    m=Math.max(m,primes.reduce((s,p)=>s+Og.filter(([z,a])=>dot(a,b)%p===0).length,0));
   }return m;
 });
 for(let x=0;x<8;x++){
  const X=mask(x,3), realA=+(dot(A[0],X.slice(0,2))>=0), realL=realA^X[2], realB=+(dot(A[1],[realL,realA])>=0);
  let paths=0, accepts=0;
  for(const p of primes)for(const q of primes)
   for(const [z,a] of O[0])if(dot(a,X.slice(0,2))%p===0){
    const L=z^X[2];
    if(z!==realA)++dependent;
    for(const [v,b] of O[1])if(dot(b,[L,z])%q===0){
      ++paths;accepts+=v;
      if(dot(a,X.slice(0,2))!==0||dot(b,[L,z])!==0)++falsePaths;
    }
   }
  ck(paths<=M[0]*M[1],"conditional primes branching");
  ck(accepts>=9*realB&&accepts-9*realB<=paths-9,"one-sided acceptance");++histChecks;
 }
 ++circuitCases;
}
const e=4,modN=16;
const zero=()=>Array(e).fill(0), E=x=>Array.from({length:e},(_,i)=>i?0:divmod(x,modN));
const add=(a,b)=>a.map((x,i)=>divmod(x+b[i],modN));
const sub=(a,b)=>a.map((x,i)=>divmod(x-b[i],modN));
const mul=(a,b)=>{
 const c=Array(2*e-1).fill(0);
 for(let i=0;i<e;i++)for(let j=0;j<e;j++)c[i+j]+=a[i]*b[j];
 for(let i=c.length-1;i>=e;i--){c[i-e]-=c[i];c[i-e+1]-=c[i];}
 return c.slice(0,e).map(x=>divmod(x,modN));
};
const equal=(a,b)=>a.every((x,i)=>x===b[i]);
const isUnit=a=>a.some(x=>x&1);
const inv=a=>{
 const isOne=b=>b.every((x,i)=>(x&1)===(i===0?1:0));
 let z=Array.from({length:16},(_,i)=>mask(i,e)).find(x=>isOne(mul(a,x)));
 ck(z,"irreducible/residue inverse");
 for(let r=1;r<4;r*=2)z=mul(z,sub(E(2),mul(a,z)));
 ck(equal(mul(a,z),E(1)),"unit inverse");++unitChecks;return z;
};
const pow=(a,k)=>{let b=E(1);for(let j=0;j<k;j++)b=mul(b,a);return b;};
function interp(f){
 const d=f.length,nodes=Array.from({length:d},(_,i)=>mask(i,e)), A=[];
 for(let k=0;k<d;k++)A.push(nodes.map(u=>pow(u,k)).concat([E(f[k])]));
 for(let c=0;c<d;c++){
  const i=A.findIndex((a,i)=>i>=c&&isUnit(a[c]));
  ck(i>=c,"Vandermonde pivot");[A[i],A[c]]=[A[c],A[i]];
  const iv=inv(A[c][c]);A[c]=A[c].map(t=>mul(t,iv));
  for(let j=0;j<d;j++)if(j!==c){const k=A[j][c];A[j]=A[j].map((t,l)=>sub(t,mul(k,A[c][l])));}
 }
 const w=A.map(t=>t[d]);
 for(let k=0;k<d;k++){
  const f0=nodes.reduce((s,u,j)=>add(s,mul(w[j],pow(u,k))),E(0));
  ck(equal(f0,E(f[k])),"Vandermonde equality");++interpolation;
 }
 return [nodes,w];
}
for(const p of [2,3,5]){
 for(let t=0;t<8;t++){
  const a=Array.from({length:3},()=>rnd(p)), D=a.reduce((s,v)=>s+v,0);
  const f=Array.from({length:D+1},(_,i)=>+(i%p===0)),[U,W]=interp(f);
  let result=E(0),exact=0;
  for(let x=0;x<4;x++){
   const X=mask(x,2);exact+=+(dot(a,X)%p===0);
   let y=E(0);for(let i=0;i<U.length;i++){
    let term=mul(W[i],pow(U[i],a[0]));
    for(let j=0;j<2;j++)term=mul(term,pow(U[i],a[j+1]*X[j]));
    y=add(y,term);
   }
   ck(equal(y,E(+(dot(a,X)%p===0))),"separated unary factor");
   result=add(result,y);
  }
  ck(equal(result,E(exact)),"ring decode");
 }
}
for(let t=0;t<30;t++){
 const v=Array.from({length:5},()=>1+rnd(7)), th=1+rnd(20), S=new Set([0]);
 for(const w of v)for(const z of [...S])S.add(z+w);
 let q;
 for(let p=2;!q;p++){
  if(Array.from({length:p-2},(_,i)=>i+2).some(i=>p%i===0))continue;
  if(new Set([...S].map(z=>z%p)).size===S.size)q=p;
 }
 const lookup=new Map([...S].map(z=>[z%q,+(z>=th)]));
 const cl=[...new Set(v)], d=cl.map(w=>v.filter(z=>z===w).length), product=d.reduce((s,z)=>s*(z+1),1);
 for(let x=0;x<32;x++){
  const X=mask(x,5), trueScore=v.reduce((s,w,i)=>s+w*X[i],0), res=v.reduce((s,w,i)=>s+(w%q)*X[i],0)%q;
  ck(lookup.get(res)===+(trueScore>=th),"collision-free support");++supportCases;
  const c=cl.map(w=>v.reduce((s,u,i)=>s+(u===w?X[i]:0),0));
  let key=0,P=1;for(let i=0;i<d.length;i++){key+=P*c[i];P*=d[i]+1;}
  ck(key<product,"class key range");
  for(let z=0;z<2;z++){
   const K=key+product*z, zz=Math.floor(K/product);let j=K%product,S=0;
   for(let i=0;i<d.length;i++){S+=cl[i]*(j%(d[i]+1));j=Math.floor(j/(d[i]+1));}
   ck(S===trueScore&&zz===z&&(z===+(S>=th))===(z===+(trueScore>=th)),"class relation key");++weightClassCases;
  }
 }
}
console.log(JSON.stringify({circuitCases,histChecks,falsePaths,dependent,interpolation,unitChecks,supportCases,weightClassCases}));

