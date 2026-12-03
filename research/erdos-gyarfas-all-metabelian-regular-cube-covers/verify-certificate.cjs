'use strict';
const assert=require('node:assert/strict');
const {range,build}=require('./field.cjs');
const E0=[];for(let a=0;a<8;a++)for(let j=0;j<3;j++){const b=a^(1<<j);if(a<b)E0.push([a,b]);}
const Tree=new Set(['0,1','0,2','0,4','1,3','1,5','2,6','3,7']);
const vertex=8;
const Raw=Array.from({length:8},()=>Array(8).fill(0));
let serial=1;for(const [a,b]of E0)if(!Tree.has([a,b].join())){Raw[a][b]=serial;Raw[b][a]=-serial++;}
const K4=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
const KL=[[0,1],[1,2],[3,4],[4,5],[0,3],[1,4],[2,5],[0,3],[2,5]];
const KB=[0,1,2].flatMap(a=>[3,4,5].map(b=>[a,b]));
const dyad=n=>n>0&&(n&(n-1))===0;
function verify(cert,group){
 const [C,kind,s,z,w]=cert,{R,mul,inv}=group;
 const chord=C.slice(),G=Array.from({length:8},()=>Array(8).fill(-1)),E=[];
 for(const [a,b]of E0){
  const f=Tree.has([a,b].join())?0:chord.shift();assert(f>=0&&f<R.length);
  G[a][b]=f;G[b][a]=inv(f);E.push([a,b,f]);
 }
 assert(!chord.length);
 if(kind==='barbell'){
   const A=build(vertex,E,R,mul),[X,Y,P]=[s,z,w];
   assert(X.length>=4&&Y.length>=4&&dyad(X.length)&&dyad(Y.length)&&P.length>=2);
   assert(dyad(X.length+Y.length+2*(P.length-1)));
   const S=X.concat(Y,P.slice(1,-1));
   assert(new Set(S).size===S.length&&S.every(v=>Number.isInteger(v)&&v>=0&&v<A.length));
   assert(X.includes(P[0])&&Y.includes(P.at(-1)));
   function check(w,close){
      const V=Array(5).fill(0),n=close?w.length:w.length-1;
      for(let i=0;i<n;i++){
         const a=w[i],b=w[(i+1)%w.length];
         assert(A[a].includes(b));
         const k=Raw[a%vertex][b%vertex];
         if(k)V[Math.abs(k)-1]+=Math.sign(k);
      }return V;
   }
   const a=check(X,true),b=check(Y,true);check(P,false);
   assert(a.every(x=>x%2===0)&&b.every(x=>x%2===0));
   assert(a.every((x,i)=>b.every((y,j)=>x*y===a[j]*b[i])));
   return;
 }
 assert(dyad(s));
 const L=z.map(a=>a.split('').map(Number));
 const S=kind==='k4'?K4:kind==='ladder'?KL:KB;
 assert(kind==='k4'||kind==='ladder'||kind==='k33');
 assert.equal(L.length,S.length);
 const order=kind==='ladder'?[0,1,4,2,3,5,6,7,8]:kind==='k33'?[0,1,2,3,6,4,5,7,8]:range(6);
 let B=new Map([[0,[L[0][0],0]]]),used=new Set([L[0][0]]);
 for(const id of order){
   let [a,b]=S[id],P=L[id];if(!B.has(a)){[a,b]=[b,a];P=P.slice().reverse();}let [v,g]=B.get(a);
   const n=s*(kind==='ladder'&&id>=7?3:1);
   assert(P.length===n+1&&P[0]===v);
   const interior=new Set();
   for(let h=1;h<P.length;h++){
      const w=P[h];assert(w>=0&&w<vertex&&G[v][w]>=0);
      g=mul(g,G[v][w]);v=w;
      if(h+1<P.length){
        const u=vertex*g+v;assert(!used.has(u)&&!interior.has(u));interior.add(u);
      }
   }
   const u=vertex*g+v;
   if(B.has(b)){assert.deepEqual(B.get(b),[v,g]);}
   else{assert(!used.has(u));B.set(b,[v,g]);used.add(u);}
   assert(!interior.has(u));for(const x of interior)used.add(x);
 }
 assert.equal(used.size,(kind==='k4'?6*s-2:kind==='ladder'?13*s-3:9*s-3));
}
module.exports={verify};
