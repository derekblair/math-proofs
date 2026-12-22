'use strict';
const {blocksOf}=require('./solver');
const depthLabels=[3,5,6,9,10,12],comps=[3,5,9];
const pc=x=>{let n=0;for(;x;x&=x-1n)n++;return n;};
const msk=p=>p.reduce((s,x)=>s|(1n<<BigInt(x)),0n);
const depth=i=>24+2*depthLabels.indexOf(i);
const shared=i=>msk([depth(i),depth(i)+1,...[0,1,2,3].filter(j=>!(i>>j&1)).map(j=>36+j)]);
const boundary=(s)=>msk(depthLabels.filter(i=>i===s||i===(15^s)).flatMap(i=>[depth(i),depth(i)+1]));
const singleMask=((1n<<24n)-1n)^255n;
const U=(1n<<40n)-1n;
function compatible(a,b){
 let n=0;
 for(const x of a)for(const y of b){
  if(x===y){if(++n>1)return false;}
  else if(pc(x&y)>1)return false;
 }
 return true;
}
function solve(seed,rows,cap=200000) {
 const raw=blocksOf(seed,rows);
 const F=raw.slice(16,28).map(msk),B=raw.slice(28).map((l,i)=>({v:msk(l),depth:rows[i].kind==='0112'?l[1]:-1}));
 if(new Set([...F,...B.map(x=>x.v)]).size!==F.length+B.length)throw Error('duplicated block');
 const G=B.filter(r=>r.depth<0).map(r=>r.v);
 const H=Array.from({length:12},(_,i)=>B.filter(r=>r.depth===24+i).map(r=>r.v));
 let ticks=0;
 const exhausted={};
 const step=()=>{if(++ticks>cap)throw exhausted;};
 let halfCounts=[0,0,0],num=[];
 const domains=[];
 function search(axis){
  const E=F.filter(b=>!(b&boundary(axis))),target=U^shared(axis)^shared(15^axis);
  if(E.length!==8)throw Error('exact fixed count');
  const [a,b]=comps.filter(x=>x!==axis), out=[];
  const depths=[a,b].map(x=>[depth(x),depth(x)+1,depth(15^x),depth(15^x)+1]);
  function visitSides(f,g,w){
   if((w&target)!==w)throw Error('bad fixed block');
   const left=target^w;
   function half(ls){
    const ds=ls.filter(x=>left>>BigInt(x)&1n);
    const patterns=[];
    function rec(i,m,r){
     step();
     if(i===ds.length){patterns.push([m,r.slice()]);return;}
     for(const x of H[ds[i]-24])if((x&left)===x&&!(x&m)){
      r.push(x);rec(i+1,m|x,r);r.pop();
     }
    }
    rec(0,0n,[]);
    return patterns;
   }
   const A=half(depths[0]),B=half(depths[1]),map=new Map();
   halfCounts[comps.indexOf(axis)]+=A.length+B.length;
   for(const [m,r] of A){let v=map.get(m);if(!v){v=[];map.set(m,v);}v.push(r);}
   for(const [m,r] of B)for(const q of map.get(left^m)??[]){
    step();
    const rec=[...f,...g,...q,...r];
    if(rec.length!==8||rec.reduce((n,v)=>n|v,0n)!==target)throw Error('join');
    out.push(rec);
   }
  }
  function useSingletons(i,k,w,g,f){
   step();
   if(k===0){visitSides(f,g,w);return;}
   for(let j=i;j<=G.length-k;j++)if(!(G[j]&w)&&(G[j]&~singleMask)===0n){
    g.push(G[j]);useSingletons(j+1,k-1,w|G[j],g,f);g.pop();
   }
  }
  function useFixed(i,m,a){
   step();
   useSingletons(0,a.length,m,[],a);
   for(let j=i;j<E.length;j++)if(!(m&E[j])){a.push(E[j]);useFixed(j+1,m|E[j],a);a.pop();}
  }
  useFixed(0,0n,[]);
  return out;
 }
 try{
  for(const s of comps){
   const D=search(s);num.push(D.length);domains.push(D);
   if(!D.length)return {status:'no-opposite-cover',counts:num,ticks,halfCounts};
  }
  for(const a of domains[0])for(const b of domains[1]){
   step();if(!compatible(a,b))continue;
   for(const c of domains[2]){
    step();if(compatible(a,c)&&compatible(b,c))return {status:'compatible',counts:num,ticks,halfCounts};
   }
  }
  return {status:'no-compatible-opposite-cover',counts:num,ticks,halfCounts};
 }catch(e){
  if(e!==exhausted)throw e;
  return {status:'budget',counts:num,ticks,halfCounts};
 }
}
module.exports={solve,compatible};
