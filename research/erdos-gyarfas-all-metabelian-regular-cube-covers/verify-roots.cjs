'use strict';
const {aff,field,range}=require('./field.cjs'),fs=require('node:fs'),assert=require('node:assert/strict');
const p=+process.argv[2],d=+process.argv[3],M=+process.argv[4],root=+process.argv[5],F=field(p,d);
const CP=JSON.parse(fs.readFileSync(0,'utf8'));
const {K}=aff(M,root,F);
const path=require('node:path');
const ex=w=>w.reduce((a,b)=>a+(b===5?1:b===-5?-1:0),0);
const pairs=CP.filter(([,a,b])=>Math.abs(ex(a))===1||Math.abs(ex(b))===1);
const add=F.add,neg=F.neg,mul=F.prod,sub=(x,y)=>add(x,neg(y)),W=range(F.N);
const rev=W.map(x=>x&&W.find(y=>mul(x,y)===1));
const inc=(m,i,c)=>{const a=add(m.get(i)??0,c);if(a)m.set(i,a);else m.delete(i);};
const trim=x=>{while(x.length&&!x.at(-1))x.pop();return x;};
function plus(A,B){const C=[];for(let i=0;i<Math.max(A.length,B.length);i++)C.push(add(A[i]??0,B[i]??0));return trim(C);}
function scale(A,a){return trim(A.map(x=>mul(x,a)));}
function product(A,B){
 if(!A.length||!B.length)return [];
 const Z=Array(A.length+B.length-1).fill(0);
 for(let i=0;i<A.length;i++)if(A[i])for(let j=0;j<B.length;j++)if(B[j])Z[i+j]=add(Z[i+j],mul(A[i],B[j]));
 return trim(Z);
}
function divide(A,B){
 const R=A.slice(),Q=Array(Math.max(0,A.length-B.length+1)).fill(0);
 const s=rev[B.at(-1)];assert(s);
 while(R.length>=B.length){
   const e=R.length-B.length,c=mul(R.at(-1),s);Q[e]=c;
   for(let j=0;j<B.length;j++)R[j+e]=sub(R[j+e],mul(c,B[j]));
   trim(R);
 }
 return [trim(Q),R];
}
function gcd(A,B){while(B.length){const r=divide(A,B)[1];A=B;B=r;}return A.length?scale(A,rev[A.at(-1)]):[];}
const rootBound=Array(M+1).fill(0);rootBound[0]=neg(1);rootBound[M]=1;
function outside(A){
 if(!A.length)return A;
 let i=A.findIndex(x=>x);if(i>0)A=A.slice(i);
 for(;;){
   const B=gcd(A,rootBound);
   if(B.length<=1)return A;
   const [Q,R]=divide(A,B);assert(!R.length);A=Q;
 }
}
const permutations=[];
function perm(s,left){if(!left.length){let z=0;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)if(s[i]>s[j])z++;permutations.push([z%2?neg(1):1,s]);return;}for(const a of left)perm(s.concat(a),left.filter(x=>x!==a));}
perm([],range(4));
function det(A){let Z=[];for(const [sg,I] of permutations){let P=[sg];for(let i=0;i<4&&P.length;i++)P=product(P,A[i][I[i]]);Z=plus(Z,P);}return Z;}
const all=range(M).filter(x=>!(p===13&&M===12)||M/gcdN(M,x)<=4);
function gcdN(a,b){return b?gcdN(b,a%b):a;}
const data=JSON.parse(fs.readFileSync(path.join(__dirname,`roots-${p}-${d}-${M}-${root}.json`),'utf8'));
const certs=new Map(data.map(z=>[z.angles.join(),z.minors]));
assert.equal(certs.size,data.length);
let verified=0;
for(const a of all)for(const b of all)for(const c of all)for(const d0 of all){
 const phase=[a,b,c,d0].map(i=>K[i]),cache=new Map();
 function evaluate(w){
   const key=w.join();if(cache.has(key))return cache.get(key);
   let c=1,e=0,V=range(4).map(()=>new Map());
   for(const x of w){
     const i=Math.abs(x)-1;
     if(i===4)e+=x<0?-1:1;
     else{
       inc(V[i],e,mul(c,x>0?1:neg(rev[phase[i]])));
       c=mul(c,x>0?phase[i]:rev[phase[i]]);
     }
   }
   const z={c,e,V};cache.set(key,z);return z;
 }
 const rows=pairs.map(([,u,w])=>{
   const x=evaluate(u),y=evaluate(w),maps=range(4).map(j=>{
      const P=new Map();
      for(const [e,v]of x.V[j]){inc(P,e,v);inc(P,e+y.e,neg(mul(v,y.c)));}
      for(const [e,v]of y.V[j]){inc(P,e,neg(v));inc(P,e+x.e,mul(v,x.c));}
      return P;
   });
   const all=maps.flatMap(m=>[...m.keys()]);const lo=all.length?Math.min(...all):0,hi=all.length?Math.max(...all):-1;
   return maps.map(P=>trim(range(hi-lo+1).map(i=>P.get(i+lo)??0)));
 });
 const angle=[a,b,c,d0].join(),minors=certs.get(angle);
 assert(minors?.length);
 let G=[];
 for(const v of minors){
   assert(v.length===4&&new Set(v).size===4&&v.every(i=>Number.isInteger(i)&&i>=0&&i<rows.length));
   let X=outside(det(v.map(i=>rows[i])));
   if(X.length)G=G.length?gcd(G,X):X;
 }
 assert.equal(G.length,1,`Off-order shared root at ${p} ${M} ${angle}`);
 certs.delete(angle);verified++;
}
assert.equal(certs.size,0);
console.log(`F_${F.N}, bound ${M}: verified saturation of ${verified} angular profiles`);
