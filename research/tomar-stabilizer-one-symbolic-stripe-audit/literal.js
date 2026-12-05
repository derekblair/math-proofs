'use strict';
const perm=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const square=[];
for(const a of perm)for(const b of perm)for(const c of perm){
 const M=[a,b,c];if([0,1,2].every(j=>new Set(M.map(r=>r[j])).size===3))square.push(M);
}
const bit=Array.from({length:108},(_,i)=>1n<<BigInt(i)), cache=new Map();
const divs=[[0,5],[1,4],[2,3]];
function options({p,q,L}){
 const key=JSON.stringify([p,q,L]);if(cache.has(key))return cache.get(key);
 const out=new Set();
 for(const M of square){
  if(p===0&&(M[0][0]!==0||M[0][1]!==1))continue;
  const T=L.map((Z,t)=>perm.map(V=>V.reduce((m,x,j)=>{
   const z=Z[j],y=M[t][x];
   return m|bit[12*z+3*p+x]|bit[12*z+3*q+y];
  },0n)));
  for(const a of T[0])for(const b of T[1])if(!(a&b)){
   const u=a|b;for(const c of T[2])if(!(u&c))out.add(u|c);
  }
 }
 const X=[...out];cache.set(key,X);return X;
}
function literalSurvives(states,omit){
 // Each nonrepeating partial symbol placement is retained.
 // We do not require slots reserved for the omitted pair to be filled.
 const X=states.filter((_,i)=>!divs[omit].includes(i)).map(options);
 let nodes=0;
 function search(K,U){
  nodes++;
  if(!K.length)return true;
  let best=null,idx=-1;
  for(const [i,G] of K.entries()){
   const C=G.filter(q=>!(q&U));
   if(!C.length)return false;
   if(best===null||C.length<best.length){idx=i;best=C;}
  }
  const Y=K.filter((_,i)=>i!==idx);
  return best.some(q=>search(Y,U|q));
 }
 return {sat:search(X,0n),nodes};
}
module.exports={literalSurvives,options};
