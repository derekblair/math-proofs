'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict'),path=require('node:path');
const input=JSON.parse(fs.readFileSync(0,'utf8')),M=6;
const C=JSON.parse(fs.readFileSync(path.join(__dirname,'finite.json'),'utf8'));
const range=n=>Array.from({length:n},(_,i)=>i);
const perm=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const gcd=(a,b)=>b?gcd(b,a%b):a;
const key=(...v)=>v.join(',');
const failed=new Set(input.angleBad.map(v=>key(...v)));
const failedSign=new Set(input.signBad.map(v=>key(...v)));
const expected=[
 [3,1,2,2,10],[5,1,2,4,18],[7,1,2,6,28],[11,1,2,10,1],
 [7,1,3,2,93],[13,1,3,3,0],[3,2,4,3,0],[5,1,4,2,132],[13,1,4,5,0],
 [7,1,6,3,1],[13,1,6,4,0],[13,1,12,2,0]];
assert.equal(C.length,expected.length);
for(let k0=0;k0<C.length;k0++){
 const data=C[k0], [p,d,m,root]=data.field;
 assert.deepEqual(data.field,expected[k0].slice(0,4));
 const mP=x=>(x%p+p)%p;
 const F=p**d;
 assert(d===1||d===2&&p===3);
 function plus(x,y){
  if(d===1)return mP(x+y);
  return mP(x%p+y%p)+p*mP(Math.floor(x/p)+Math.floor(y/p));
 }
 function neg(x){return d===1?mP(-x):mP(-(x%p))+p*mP(-Math.floor(x/p));}
 function mul(x,y){
  if(d===1)return mP(x*y);
  const [a,b,c,e]=[x%p,Math.floor(x/p),y%p,Math.floor(y/p)];
  return mP(a*c-b*e)+p*mP(a*e+b*c);
 }
 const K=[1];for(let i=0;i<m;i++)K.push(mul(K.at(-1),root));
 assert(K.at(-1)===1&&new Set(K.slice(0,-1)).size===m);
 const N=F*m;
 const offset=x=>Math.trunc(x/m),angle=x=>x%m;
 const compose=(a,b)=>m*plus(offset(a),mul(K[angle(a)],offset(b)))+(angle(a)+angle(b))%m;
 const inverse=a=>{const j=(m-angle(a))%m;return m*neg(mul(K[j],offset(a)))+j;};
 const T=range(N).map(a=>range(N).map(b=>compose(a,b)));
 const I=range(N).map(inverse);
 function commutes(a,b){return T[a][b]===T[b][a];}
 function qualifies(x,y){
   if(commutes(x,y)||angle(x)===0)return false;
   const i=angle(x),j=angle(y),u0=gcd(m,i),d0=gcd(u0,j),q=m/d0;
   if(q===2)return m===2&&!failedSign.has(key(p,j/d0));
   if(q<3)return false;
   for(let h=1;h<q;h++)if(gcd(h,q)===1&&(u0*h)%m===i){
     const t=range(q).find(t=>(t*h*d0)%m===j);
     if(!failed.has(key(q,u0/d0,t,p,K[h*d0])))return true;
   }
   return false;
 }
 const pair=range(N).map(a=>range(N).map(b=>qualifies(a,b)||qualifies(b,a)||qualifies(I[a],I[b])||qualifies(I[b],I[a])));
 const matrix=A=>[[0,0,0],[0,A[0],A[1]],[0,A[2],A[3]]];
 function regauge(H,a,b){
   const A=[];
   for(let i=0;i<3;i++)if(i!==a)for(let j=0;j<3;j++)if(j!==b)A.push(T[T[H[a][b]][I[H[i][b]]]][T[H[i][j]][I[H[a][j]]]]);
   return A;
 }
 function normal(A){
   const x=A.find(a=>angle(a));
   const y=A.find(a=>!commutes(x,a));
   const f=(a,c)=>plus(offset(a),mul(plus(1,neg(K[angle(a)])),c));
   const z=range(F).find(c=>f(x,c)===0);
   const w=range(F).find(c=>mul(c,f(y,z))===1);
   assert(w!==undefined);
   return A.map(a=>m*mul(w,f(a,z))+angle(a));
 }
 function cmp(a,b){for(let k=0;k<4;k++)if(a[k]!==b[k])return a[k]-b[k];return 0;}
 const proofs=new Map(data.certificates.map(a=>[key(...a.C),a]));
 assert.equal(proofs.size,data.certificates.length);
 function validate(z){
   const G=matrix(z.C),K4=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
   const L=[[0,1],[1,2],[3,4],[4,5],[0,3],[1,4],[2,5],[0,3],[2,5]];
   assert(z.target==='k4'||z.target==='ladder');
   const isL=z.target==='ladder',E=isL?L:K4,walks=z.paths,s=z.ell;
   assert(s>0&&(s&(s-1))===0&&walks.length===E.length);
   const B=new Map([[0,[walks[0][0],0]]]),marked=new Set([walks[0][0]]);
   for(const i of isL?[0,1,4,2,3,5,6,7,8]:range(6)){
     const [a,b]=E[i],w=walks[i],n=s*(isL&&i>=7?3:1);
     let [u,h]=B.get(a);assert(w[0]===u&&w.length===n+1);
     const interior=new Set();
     for(let j=1;j<w.length;j++){
       const v=w[j];
       assert(u>=0&&u<6&&v>=0&&v<6&&(u<3)!==(v<3));
       h=T[h][u<3?G[u][v-3]:I[G[v][u-3]]];
       u=v;
       if(j+1<w.length){const x=M*h+u;assert(!interior.has(x)&&!marked.has(x));interior.add(x);}
     }
     const end=M*h+u;
     if(B.has(b)){assert.deepEqual(B.get(b),[u,h]);}
     else{assert(!marked.has(end));marked.add(end);B.set(b,[u,h]);}
     assert(!interior.has(end));
     for(const v of interior)marked.add(v);
   }
   assert.equal(marked.size,isL?13*s-3:6*s-2);
 }
 for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(i!==j)
 for(let a=1;a<m;a++)for(let b=0;b<m;b++)for(let x=0;x<N;x++)for(let y=0;y<N;y++){
    const A=Array(4),W=[x,y];A[i]=a;A[j]=m+b;
    for(let z=0;z<4;z++)if(z!==i&&z!==j)A[z]=W.shift();
    if(A.slice(0,i).some(x=>angle(x))||A.slice(0,j).some(x=>!commutes(a,x)))continue;
    if(A.reduce((g,z)=>gcd(g,angle(z)),m)!==1)continue;
    const G=matrix(A);
    let ok=pair[A[0]][A[3]]||pair[A[1]][A[2]];
    for(let u=0;u<3&&!ok;u++)for(let v=0;v<3&&!ok;v++){
        if(u===0&&v===0)continue;
        const S=regauge(G,u,v);
        ok=pair[S[0]][S[3]]||pair[S[1]][S[2]];
    }
    if(ok)continue;
    const transpose=range(3).map(a=>range(3).map(b=>I[G[b][a]]));
    for(const T0 of [G,transpose])for(const v of perm)for(const w of perm){
        const H=v.map(i=>w.map(j=>T0[i][j]));
        if(cmp(A,normal(regauge(H,0,0)))>0)ok=true;
    }
    if(ok)continue;
    const f=key(...A);
    assert(proofs.has(f),`Missing marker ${p} ${m} ${f}`);
    validate(proofs.get(f));proofs.delete(f);
 }
 assert.equal(proofs.size,0);assert.equal(data.certificates.length,expected[k0][4]);
 console.log(`F_${F}, order ${m}: ${data.certificates.length} independently verified residual markers`);
}
