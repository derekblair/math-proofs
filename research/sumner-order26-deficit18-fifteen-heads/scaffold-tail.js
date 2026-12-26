'use strict';
// All labeled masks. Edge IDs are increasing lexicographic unordered pairs.
// Complete verification of historical R13, Sixteen and Safe scaffold literals.
const P=[
 ['r13-q-two-out-T6-neg',6,[[0,1],[0,5],[1,2],[1,3],[1,4]],144,140],
 ['r13-q-two-out',7,[[0,1],[0,5],[1,2],[1,3],[1,4]],0,null],
 ['r13-q-unary',6,[[0,1],[0,5],[1,2],[2,3],[2,4]],0,null],
 ['r14-x-q-out',6,[[0,1],[0,5],[1,2],[1,3],[2,4]],0,null],
 ['r14-x-q-in',6,[[0,1],[0,5],[1,2],[3,1],[2,4]],0,null],
 ['r14-x-chain',6,[[0,1],[0,5],[1,2],[2,3],[3,4]],0,null],
 ['r13-inner-in',6,[[0,1],[0,5],[1,2],[2,4],[3,2]],0,null],
 ['r13-outer-in',6,[[0,1],[0,5],[1,2],[2,4],[3,1]],0,null],
 ['r13-outer-out',6,[[0,1],[0,5],[1,2],[2,4],[1,3]],0,null],
 ['r13-b2+',6,[[0,1],[0,5],[1,2],[1,3],[3,4]],0,null],
 ['r13-b2-',6,[[0,1],[0,5],[1,2],[1,3],[4,3]],0,null],
 ['q-three-single',7,[[0,1],[0,5],[1,2],[1,3],[1,4]],0,null],
 ['q-b2-leaf',7,[[0,1],[0,5],[1,2],[2,3],[1,4]],0,null],
 ['q-b3-star',7,[[0,1],[0,5],[1,2],[2,3],[2,4]],0,null],
 ['q-b3-path',7,[[0,1],[0,5],[1,2],[2,3],[3,4]],0,null],
 ['r-two-single',6,[[0,1],[0,5],[1,2],[2,3],[2,4]],0,null],
 ['r-b2+',6,[[0,1],[0,5],[1,2],[2,3],[3,4]],0,null],
 ['r-b2-',6,[[0,1],[0,5],[1,2],[2,3],[4,3]],0,null],
];
for(const [name,n,arcs] of P.slice(3,6)) P.push([name+'-sink-deleted',5,arcs.filter(e=>!e.includes(4)).map(e=>e.map(v=>v===5?4:v)),0,null]);
for(const [name,n,arcs,want,firstWant] of P){
 if(process.argv.length>2&&!process.argv.slice(2).includes(name))continue;
 const e=Array.from({length:n},()=>Array(n)); let ct=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)e[i][j]=1<<ct++;
 const masks=2**ct, A=new Set(), target=1+Math.max(...arcs.flat());
 function add(p,left){
  if(p.length<target){for(let i=0;i<left.length;i++)add([...p,left[i]],left.filter((_,j)=>j!==i));return;}
  let y=0,x=0;
  for(const [i,j] of arcs){const u=p[i],v=p[j];if(u<v)y|=e[u][v];else x|=e[v][u];}
  A.add(y*masks+x);
 }
 add([],Array.from({length:n},(_,i)=>i));
 const Y=Int32Array.from(A,r=>Math.floor(r/masks)),X=Int32Array.from(A,r=>r%masks);
 let bad=0,first=null;
 for(let m=0;m<masks;m++){
  let i=0;
  for(;i<Y.length;i++)if((m&Y[i])===Y[i]&&!(m&X[i]))break;
  if(i===Y.length){bad++;first??=m;}
 }
 if(bad!==want||first!==firstWant)throw Error(name);
 console.log(JSON.stringify({name,n,masks,pairs:Y.length,bad,first}));
}
