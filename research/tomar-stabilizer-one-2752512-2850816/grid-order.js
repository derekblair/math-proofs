'use strict';
// A valid grid's first DFS appearance is its least row-major arrangement.
// The global least edge forces the first row and column. In that row, the
// next two edge labels force the other columns; the next row's first label
// then orders the other rows. Thus no 36-way permutation loop is needed.
function makeFastPackets(E){
 const cache=new Map();
 const em=E.map(([a,b])=>(1<<a)|(1<<b));
 const lex=(a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;};
 return function packets(mask){
  if(cache.has(mask))return cache.get(mask);
  const ids=E.flatMap((_,i)=>(mask>>i&1)?[i]:[]);
  const patterns=[];
  function visit(X,path){
   if(!X.length){patterns.push(path);return;}
   const x=X[0];
   for(let j=1;j<X.length;j++){
    const y=X[j];if(em[x]&em[y])continue;
    for(let k=j+1;k<X.length;k++){
     const z=X[k];if((em[x]|em[y])&em[z])continue;
     visit(X.filter((_,i)=>i!==0&&i!==j&&i!==k),[...path,[x,y,z]]);
    }
   }
  }
  visit(ids,[]);
  const ordered=[];
  for(const R of patterns)for(const C of patterns){
   const matrix=R.map(r=>C.map(c=>r.filter(x=>c.includes(x))));
   if(matrix.some(r=>r.some(x=>x.length!==1)))continue;
   // By first-edge normalization R[0][0] = C[0][0] = smallest edge.
   const cs=[0,1,2].sort((a,b)=>matrix[0][a][0]-matrix[0][b][0]);
   const rs=[0,1,2].sort((a,b)=>matrix[a][cs[0]][0]-matrix[b][cs[0]][0]);
   ordered.push({key:rs.flatMap(i=>cs.map(j=>matrix[i][j][0])),grid:[R,C]});
  }
  ordered.sort((a,b)=>lex(a.key,b.key));
  const result=ordered.map(x=>x.grid);
  cache.set(mask,result);
  return result;
 };
}
module.exports={makeFastPackets};
