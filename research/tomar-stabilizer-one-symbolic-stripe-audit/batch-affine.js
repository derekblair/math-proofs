'use strict';
const {options}=require('./literal');
const {profile}=require('./stripes');
const groups=[[0,5],[1,4],[2,3]];
const pair=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
const all=(1n<<108n)-1n;
const keyedColors=pair.map(P=>{
 let x=0n;
 for(let z=0;z<9;z++)for(const p of P)x|=7n<<BigInt(12*z+3*p);
 return x;
});
function batch(X,omit,fixed,cap=100000){
 const [t,u]=groups[omit], w=X.axis[omit].length;
 const eligible=(1n<<BigInt(w))-1n;
 const D=[new Map(),new Map()];
 for(let i=0;i<w;i++){
  const ij=fixed.slice();ij[omit]=i;
  // Obtain both omitted profiles independently of fixed values. The other
  // entries do not participate in the two membership indexes.
  const component=profile(X,ij,-1);
  for(const [k,f] of [t,u].entries()){
   const B=1n<<BigInt(i), d=D[k];
   for(const m of options(component[f]))d.set(m,(d.get(m)||0n)|B);
  }
 }
 const left=profile(X,fixed,omit).filter((_,i)=>!groups[omit].includes(i)).map(options);
 let marked=0n,nodes=0,finished=true,leaves=0;
 function visit(L,used){
  nodes++;
  if(nodes>cap){finished=false;return true;}
  if(!L.length){
   leaves++;
   const C=all^used;
   marked|=(D[0].get(C&keyedColors[t])||0n)&(D[1].get(C&keyedColors[u])||0n);
   return marked===eligible;
  }
  let J=-1,C=null;
  for(const [i,a] of L.entries()){
   const B=a.filter(m=>!(m&used));
   if(!B.length)return false;
   if(C===null||C.length>B.length){J=i;C=B;}
  }
  return C.some(m=>visit(L.filter((_,i)=>i!==J),used|m));
 }
 visit(left,0n);
 return {marked,finished,nodes,leaves};
}
module.exports={batch};
