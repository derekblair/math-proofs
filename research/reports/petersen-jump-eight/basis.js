const matchBasis=new Map([[2,[[1,0]]]]);
function getBasis(t){
 if(matchBasis.has(t))return matchBasis.get(t);
 const prev=getBasis(t-2), out=[];
 for(const a of prev){
   const x=a[t-3];
   const swap=a.concat(x,t-3);swap[x]=t-2;swap[t-3]=t-1;
   out.push(swap,a.concat(t-1,t-2));
 }
 matchBasis.set(t,out);return out;
}
function makesCycle(a,b){
 let v=0;
 for(let j=0;j<a.length/2;j++){
   v=b[a[v]];
   if(v===0)return 2*j+2===a.length;
 }
 return false;
}
function project(a){
 let bits=0n;
 for(const b of getBasis(a.length))bits=(bits<<1n)|BigInt(makesCycle(a,b));
 return bits;
}
function restrictMatching(M,active){
 const ix=new Map(active.map((u,i)=>[u,i]));
 return active.map(u=>ix.get(M[u]));
}
function spanningSubset(old,rows){
 const basis=new Map(), t=getBasis(old.length).length;
 function reduce(x){
   let combination=0n;
   for(let i=t-1;i>=0;i--)if((x>>BigInt(i))&1n){
      if(!basis.has(i))return {x,i,combination};
      const entry=basis.get(i);x^=entry[0];combination^=entry[1];
   }
   return {x,combination};
 }
 for(let j=0;j<rows.length;j++){
   const v=reduce(project(rows[j]));
   if(v.x)basis.set(v.i,[v.x,v.combination^(1n<<BigInt(j))]);
 }
 const z=reduce(project(old));
 if(z.x)return null;
 return rows.map((_,i)=>i).filter(i=>(z.combination>>BigInt(i))&1n);
}

