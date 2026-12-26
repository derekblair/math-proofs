'use strict';
const cases=[
 ['q-two-out-T6',6,[[0,1],[0,5],[1,2],[1,3],[1,4]],144,140],
 ['q-two-out-T7',7,[[0,1],[0,5],[1,2],[1,3],[1,4]],0,null],
 ['q-unary-T6',6,[[0,1],[0,5],[1,2],[2,3],[2,4]],0,null],
];
for(const [name,n,arcs,want,firstWant] of cases){
 const e=Array.from({length:n},()=>Array(n));
 let ct=0; for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)e[i][j]=1<<ct++;
 const masks=2**ct, A=new Set();
 function add(p,left){
  if(p.length<6){for(let i=0;i<left.length;i++)add([...p,left[i]],left.filter((_,j)=>j!==i));return;}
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
