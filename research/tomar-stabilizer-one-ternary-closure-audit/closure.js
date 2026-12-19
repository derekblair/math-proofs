'use strict';
const masks45=Array.from({length:46},(_,i)=>1n<<BigInt(i));
function packed(r){
 let pos=0n, neg=0n;
 for(const [i,v] of r.entries())if(v===1)pos|=masks45[i];else if(v===2)neg|=masks45[i];
 return [pos,neg];
}
function add(A,B){
 const [a,b]=A,[c,d]=B;
 const ma=~(a|b),mb=~(c|d);
 return [(a&mb)|(c&ma)|(b&d),(b&mb)|(d&ma)|(a&c)];
}
const iszero=([a,b])=>!(a|b);
const neg=([a,b])=>[b,a];
function lead([a,b]){const x=a|b;return x&-x;}
const normal=(r,p=lead(r))=>r[0]&p?r:neg(r);
const keyForm=([a,b])=>(a<<45n)|b;
function reduce(row,basis){
 for(const {row:r,pivot} of basis){
  if(row[0]&pivot)row=add(row,neg(r));
  else if(row[1]&pivot)row=add(row,r);
 }
 return row;
}
function extend(row,basis){
 const r=reduce(row,basis);
 if(iszero(r))return false;
 const pivot=lead(r);
 const at=basis.findIndex(x=>x.pivot>pivot);
 const node={row:normal(r,pivot),pivot};
 if(at<0)basis.push(node);else basis.splice(at,0,node);
 return true;
}
function closeTernary({R,I,varCount}){
 if(varCount!==45||R.length!==38||I.length!==60||
  R.at(-2).some((v,j)=>v!==+(j===36||j===45))||
  R.at(-1).some((v,j)=>v!==+(j===18))||
  R.some((r,j)=>r.length!==46||j!==36&&r[45]!==0)||
  I.some(r=>r.length!==46||r[45]!==0))throw Error('unexpected gauge');
 const fixedB=keyForm(normal(packed(R.at(-2).slice(0,45))));
 if(!I.some(r=>keyForm(normal(packed(r)))===fixedB))throw Error('missing nonzero scale');
 const basis=[];
 for(let i=0;i<R.length;i++)if(i!==R.length-2)extend(packed(R[i]),basis);
 const original=basis.length;
 let forms=I.map(packed),rounds=0, bulk=0;
 while(true){
  rounds++;
  const seen=new Map();
  for(const row of forms){
   const reduced=reduce(row,basis);
   if(iszero(reduced))return {dead:true,rounds,forced:basis.length-original,bulk};
   const canonical=normal(reduced);
   seen.set(keyForm(canonical),canonical);
  }
  forms=[...seen.values()];
  let extra=0;
  for(const [i,a] of forms.entries())for(let j=i+1;j<forms.length;j++){
   const b=forms[j], sum=add(a,b), diff=add(a,neg(b));
   const needSum=seen.has(keyForm(normal(sum))), needDiff=seen.has(keyForm(normal(diff)));
   if(needSum&&needDiff)return {dead:true,rounds,forced:basis.length-original,bulk,fullLine:true};
   if(needSum&&extend(diff,basis))extra++;
   if(needDiff&&extend(sum,basis))extra++;
  }
  bulk+=extra;
  if(!extra)return {dead:false,rounds,forced:basis.length-original,bulk,basis,forms};
 }
}
function componentCount(closure){
 if(closure.dead)return {ways:0n,nodes:0};
 const pivots=[], dependent=[];
 let dimension=0;
 for(const form of closure.forms){
  let reduced=form, expansion=[0n,0n];
  for(const {row,pivot,rep} of pivots){
   if(reduced[0]&pivot){reduced=add(reduced,neg(row));expansion=add(expansion,rep);}
   else if(reduced[1]&pivot){reduced=add(reduced,row);expansion=add(expansion,neg(rep));}
  }
  if(iszero(reduced)){dependent.push(expansion);continue;}
  const pivot=lead(reduced);
  let rep=add([masks45[dimension++],0n],neg(expansion));
  if(reduced[1]&pivot){rep=neg(rep);reduced=neg(reduced);}
  const i=pivots.findIndex(x=>x.pivot>pivot);
  const e={row:reduced,pivot,rep};
  if(i<0)pivots.push(e);else pivots.splice(i,0,e);
 }
 const groups=Array.from({length:dimension},(_,i)=>i);
 const cols=dependent.map(F=>groups.flatMap((_,i)=>F[0]&masks45[i]?[[i,1]]:F[1]&masks45[i]?[[i,2]]:[]));
 for(const a of cols){
  const target=groups[a[0][0]];
  for(const [i] of a){const old=groups[i];for(let j=0;j<groups.length;j++)if(groups[j]===old)groups[j]=target;}
 }
 const components=[...new Set(groups)].map(g=>{const X=groups.flatMap((u,i)=>u===g?[i]:[]);
  const R=cols.filter(a=>groups[a[0][0]]===g);
  return {X,R};
 });
 let ways=1n,nodes=0;
 const val=new Int8Array(dimension);
 for(const {X,R} of components){
  if(!R.length){ways*=2n**BigInt(X.length);continue;}
  const order=X.slice().sort((a,b)=>R.filter(x=>x.some(t=>t[0]===b)).length-R.filter(x=>x.some(t=>t[0]===a)).length);
  const check=order.map((_,i)=>R.filter(a=>Math.max(...a.map(([j])=>order.indexOf(j)))===i));
  let local=0;
  function search(i){
   nodes++;
   if(i===order.length){local++;return;}
   for(const x of [1,2]){
    val[order[i]]=x;
    if(check[i].every(a=>a.reduce((n,[j,c])=>n+val[j]*c,0)%3))search(i+1);
   }
  }
  search(0);
  ways*=BigInt(local);
  if(!ways)break;
 }
 const free=45-closure.basis.length-dimension;
 if(free<0)throw Error('invalid dimension');
 const full=ways*3n**BigInt(free);
 if(full%2n)throw Error('bad scale parity');
 return {ways:full/2n,dimension,free,nodes,componentSizes:components.map(c=>c.X.length),forms:closure.forms.length};
}



module.exports={closeTernary,componentCount};
