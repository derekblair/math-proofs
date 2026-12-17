const result = (() => {

let rows=0, triples=0, contactPatterns=0
for(let k=3;k<=500;k++){
 const n=2*k-1
 for(let q=0;q<n;q++){
  const l=n-q
  const outside=2*n-1+Math.max(0,n-2-q)
  const deficit2=q>=k+1?(n+2*q-1)*l:n*(n-1)
  const elementary2=q>=k+1?(n+3*q-1)*l:n*(n-1)
  const tightCase=l===1?1:0
  if(2*l*outside+deficit2-2*tightCase>14*(k-1)*l)throw Error("EG cutoff")
  if(2*l*outside+elementary2-2*tightCase>16*(k-1)*l)throw Error("elementary cutoff")
  for(let a=0;a<=Math.min(2,n-2);a++) {
   const total=a===0?2*q:q+n-2
   if(total>2*q+Math.max(0,n-2-q))throw Error("partner budget")
  }
  rows++
 }
}
for(let q=4;q<=14;q+=2)for(let r=0;r<=q/2;r++){
 const missing=Array.from({length:q},(_,i)=>i<2*r?(i^1):-1)
 function adj(i,j){return i!==j&&missing[i]!==j}
 const walk=[];for(let i=0;i<q;i++)for(let j=0;j<q;j++)for(let m=0;m<q;m++)
  if(adj(i,j)&&adj(j,m)&&i!==m){walk.push([i,j,m]);triples++}
 if(walk.length===0)throw Error("no triple")
 // For each light vertex contact set, test the proof's local capacity.
 // To avoid a cycle with exactly q-1 old vertices, its partners cannot
 // include endpoints of a path on that many old vertices.
 function hasPath(a,b){
  function visit(v,used,count){
   if(count===q-1)return adj(v,b)
   for(let x=0;x<q;x++)if(x!==b&&!(used>>x&1)&&adj(v,x))if(visit(x,used|1<<x,count+1))return true
   return false
  }
  return visit(a,1<<a,2)
 }
 const invalid=Array(q).fill(0)
 for(let a=0;a<q;a++)for(let b=a+1;b<q;b++)if(hasPath(a,b))invalid[a]|=1<<b
 let best=0
 for(let mask=0;mask<1<<q;mask++){
  let good=true,count=0
  for(let a=0;a<q;a++)if(mask>>a&1){count++;if(invalid[a]&mask){good=false;break}}
  if(good)best=Math.max(best,count)
  contactPatterns++
 }
 if(best>=q || (q>=6&&best!==1))throw Error("unexpected maximum contact set "+best)
}
return {rows,triples,contactPatterns}

})();
console.log(JSON.stringify(result));
