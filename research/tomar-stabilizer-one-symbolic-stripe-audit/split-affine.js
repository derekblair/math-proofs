'use strict';
// Independent exact decision by forbidden-affine-value substitution.
// All rows are affine polynomials f(x)=sum c_i*x_i + c_n modulo 3;
// equalities require 0, inequalities require nonzero.
// Unlike the primary emitter, branch on an actual required nonzero form,
// not a coordinate (two branches, f=1 or f=2). It checks emptiness only.
const add = [0,1,2,1,2,0,2,0,1], sub=[0,2,1,1,0,2,2,1,0];
const neg=[0,2,1];
function eliminate(row,pivot,j){
 const t=row[j]===1?sub:add;
 for(let k=j;k<row.length;k++) row[k]=t[3*row[k]+pivot[k]];
}
function splitDecide({R,I,varCount:n}){
 const eq=R.map(x=>x.slice()); 
 for(const r of eq)r[n]=neg[r[n]];
 let rank=0; const ecols=[];
 for(let col=0;col<n;col++){
  let k=rank;while(k<eq.length&&!eq[k][col])k++;
  if(k===eq.length)continue;
  [eq[k],eq[rank]]=[eq[rank],eq[k]];
  const p=eq[rank];
  if(p[col]===2)for(let j=col;j<=n;j++)p[j]=neg[p[j]];
  for(let k=rank+1;k<eq.length;k++)if(eq[k][col])eliminate(eq[k],p,col);
  ecols.push(col);rank++;
 }
 if(eq.slice(rank).some(r=>r[n]))return {sat:false,nodes:0,rank};
 const rem=Array.from({length:n},(_,i)=>i).filter(i=>!ecols.includes(i));rem.push(n);
 const forms=I.map(r=>{
  const p=r.slice();p[n]=neg[p[n]];
  for(let k=0;k<rank;k++)if(p[ecols[k]])eliminate(p,eq[k],ecols[k]);
  return Int8Array.from(rem,i=>p[i]);
 });
 let nodes=0;
 function visit(rows){
  nodes++;
  const z=rows[0]?.length-1;
  if(!rows.length)return true;
  const keep=[]; const seen=new Map();
  let best=null,sparsity=Infinity;
  for(const row of rows){
   let c=0,first=-1;
   for(let i=0;i<z;i++)if(row[i]){c++;if(first<0)first=i;}
   if(!c){if(!row[z])return false;continue;}
   // Normalize identical linear heads and combine their forbidden values.
   if(row[first]===2)for(let i=first;i<=z;i++)row[i]=neg[row[i]];
   const key=Buffer.from(row.subarray(0,z)).toString('base64');
   const prev=seen.get(key);
   if(prev){
    const bit=1<<row[z];
    if(prev.mask&bit)continue;
    prev.mask|=bit;
    if(prev.mask===7)return false;
   }else seen.set(key,{row,mask:1<<row[z],first,c});
   keep.push(row);
  }
  if(!keep.length)return true;
  for(const g of seen.values()){
   const n=g.c/(g.mask===1||g.mask===2||g.mask===4?1:100);
   if(n<sparsity){best=g;sparsity=n;}
  }
  const {row,mask,first}=best;
  const p=row.slice();
  // Constants included in the grouped keys above were c; the true
  // forbidden values of L are -c. Split on each compatible L value.
  for(let value=0;value<3;value++)if(!(mask&(1<<neg[value]))){
   p[z]=neg[value];const next=[];
   for(const r0 of keep){
    const r=r0.slice();
    if(r[first])eliminate(r,p,first);
    next.push(r);
   }
   if(visit(next))return true;
  }
  return false;
 }
 return {sat:visit(forms),nodes,rank};
}
module.exports={splitDecide};
