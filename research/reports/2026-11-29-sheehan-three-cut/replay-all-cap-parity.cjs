"use strict";
const ok=(x,m)=>{if(!x)throw Error(m)};
function allMatch(V){
 if(!V.length)return [[]];const out=[];
 for(let j=1;j<V.length;j++)for(const q of allMatch(V.filter((_,i)=>i!==0&&i!==j)))out.push([[V[0],V[j]],...q]);
 return out;
}
function comps(n,edges){
 const p=Array.from({length:n},(_,i)=>i);
 const get=i=>p[i]===i?i:p[i]=get(p[i]);for(const [a,b]of edges)p[get(a)]=get(b);
 return new Set(p.map((_,i)=>get(i))).size;
}
function rank(rows){
 const B=new Map;for(let x of rows)while(x){const k=x.toString(2).length;if(B.has(k))x^=B.get(k);else{B.set(k,x);break}}
 return B.size;
}
function checkClass(k){
 const n=2*k,V=Array.from({length:n},(_,i)=>i),P=V.filter(x=>x%2===0).map(x=>[x,x+1]),E=[];
 for(let x=0;x<n;x++)for(let y=x+1;y<n;y++)if((x>>1)!==(y>>1))E.push([x,y]);
 const idx=new Map(E.map(([x,y],i)=>[x*n+y,i]));
 const bit=i=>1n<<BigInt(i);
 const m=allMatch(V).filter(q=>comps(n,[...P,...q])===1);
 const Rows=m.map(q=>q.reduce((s,[x,y])=>s|bit(idx.get(x*n+y)),bit(E.length)));
 const affine=V.map(x=>E.reduce((s,[a,b],j)=>a===x||b===x?s|bit(j):s,bit(E.length)));
 affine.push(E.reduce((a,_,i)=>a|bit(i),k%2?bit(E.length):0n));
 const dot=(a,b)=>{let x=a&b,y=0;while(x){x&=x-1n;y^=1}return y};
 ok(affine.every(x=>Rows.every(r=>dot(x,r)===0)),"affine not in constraint nullspace");
 const r=rank(Rows), ar=rank(affine);
 ok(ar===E.length+1-r,"affine incomplete");
 return {k,variables:E.length+1,connected:m.length,rank:r,affineDim:ar};
}
function checkCount(k){
 const n=2*k,V=Array.from({length:n},(_,i)=>i),P=V.filter(x=>x%2===0).map(x=>[x,x+1]);
 const all=allMatch(V),good=all.filter(Q=>comps(n,[...P,...Q])===1),E=(a,b)=>a*n+b;
 const code=arr=>arr.map(x=>E(...x)).sort((a,b)=>a-b).join(",");
 const hits=new Map(),partial=new Map;
 for(const q of all)for(let m=0;m<1<<k;m++){const s=q.filter((_,i)=>m>>i&1);partial.set(code(s),s)}
 for(const q of good)for(let m=0;m<1<<k;m++){const s=code(q.filter((_,i)=>m>>i&1));hits.set(s,(hits.get(s)||0)+1)}
 let divisible=0;
 for(const [id,T]of partial){
  const c=comps(n,[...P,...T]),paths=k-T.length;
  // The components of P∪T are cycles or paths. If some are sealed, c>paths.
  let expected=0;
  if(paths===0)expected=c===1?1:0;
  else if(c===paths){expected=1;for(let i=1;i<paths;i++)expected*=2*i}
  ok((hits.get(id)||0)===expected,"contraction count");
  if(expected>0&&expected%2===0)divisible++;
 }
 return {k,full:all.length,good:good.length,prescribed:partial.size,divisible};
}
const report={weighted:[1,2,3,4,5].map(checkCount),affine:[3,4,5,6].map(checkClass)};
console.log(report);
