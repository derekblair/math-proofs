'use strict';
const rows=[[[1,2,2,4,5,5,5,10],[1,5,4,2],7],[[1,1,3,4,4,4,5,5,7],[1,5,1,5],8],[[1,2,2,2,2,3,4,5,13],[1,5,4,2],8],[[1,2,2,2,2,3,4,8,10],[1,8,4,2],9],[[1,2,2,2,2,4,6,7,8],[1,8,4,2],9],[[1,2,2,3,4,4,4,7,7],[4,2,4,2],8],[[1,2,2,4,4,5,5,5,6],[4,2,4,2],8],[[1,2,2,4,4,7,7,7],[1,2,4,2],7],[[1,2,3,4,4,4,4,5,7],[1,5,7,2],8],[[2,2,4,4,4,5,5,8],[4,2,4,2],8],[[2,2,4,4,5,5,5,7],[4,2,4,2],8],[[1,2,2,2,4,5,5,13],[1,5,4,2],8]];
const sig=Array.from({length:9},(_,i)=>[0,Math.floor(i/3),i%3]);
const cache=new Map();
const phaseMemo=new Map();
const phaseStats={probes:0,fresh:0};
function accepted(res,chosen,need){
 const [a,b,c,d]=chosen;
 const key=res.join('')+':'+chosen.join('')+':'+need;
 phaseStats.probes++;
 if(cache.has(key))return cache.get(key);
 phaseStats.fresh++;
 const h=(res.reduce((s,v)=>s+v,0)-1)/3;
 const rk=res.join('');
 if(!phaseMemo.has(rk)){
  const I=res.map((v,i)=>i).filter(i=>res[i]), Z=new Int8Array(9), W=[];
  function build(j){
   if(Z[0]>h+1||Z[1]>h+1||Z[2]>h+1)return;
   if(j===I.length){
    if(Z[0]>=h&&Z[1]>=h&&Z[2]>=h)W.push(Array.from(Z).slice(3));
    return;
   }
   const t=I[j];
   for(let p=0;p<3;p++){
    const ix=[];
    for(let r=0;r<3;r++)for(let k=0;k<res[t];k++){
     const j=3*r+(p+k+3-sig[t][r])%3;
     Z[j]++;ix.push(j);
    }
    build(j+1);
    for(const j of ix)Z[j]--;
   }
  }
  build(0);phaseMemo.set(rk,W);
 }
 function vector(i,j,p){
  const d=new Int8Array(6);
  for(let r=1;r<=2;r++){
   d[3*(r-1)+(p+3-sig[i][r])%3]++;
   d[3*(r-1)+(p+3-sig[j][r])%3]--;
  }
  return d;
 }
 const A=[0,1,2].map(p=>vector(a,b,p)),B=[0,1,2].map(p=>vector(c,d,p));
 const V=A.flatMap(u=>B.map(v=>Array.from(u,(x,i)=>x+v[i])));
 let ok=false;
 for(const h0 of phaseMemo.get(rk)){
  let matches=0;
  for(const v of V){
   if(v.every((x,i)=>i<3 ? h-1<=x+h0[i]&&x+h0[i]<=h+2 : h-2<=x+h0[i]&&x+h0[i]<=h+3))matches++;
  }
  if(matches>=need){ok=true;break;}
 }
 cache.set(key,ok);return ok;
}
function count([shape,sizes,need]){
 if(shape.reduce((a,b)=>a+b,0)!==34||sizes.some((x,i)=>x%3!==1+i%2))throw Error('bad input');
 const q=shape.concat(Array(9-shape.length).fill(0)).sort((a,b)=>a-b), v=Array(9).fill(0);
 let total=0, yes=0, pass=null, fail=null;
 function choose(p,used,sel){
  if(p===4){
   // Fix positive marker of first pair at type 0 by independent row translations.
   const s=sig[sel[0]], trans=sig.map(t=>3*((t[1]+3-s[1])%3)+(t[2]+3-s[2])%3);
   const rem=Array(9).fill(0);
   for(let i=0;i<9;i++)if(!(used>>i&1))rem[trans[i]]=v[i]%3;
   return accepted(rem,sel.map(i=>trans[i]),need);
  }
  for(let i=0;i<9;i++)if(!(used>>i&1)&&v[i]===sizes[p]){
   if(choose(p+1,used|1<<i,sel.concat(i)))return true;
  }
  return false;
 }
 function perm(j,used){
  if(j===9){
   total++;
   if(choose(0,0,[])){yes++;pass??=v.slice();}else fail??=v.slice();
   return;
  }
  let prev=-1;
  for(let i=0;i<9;i++)if(!(used>>i&1)&&q[i]!==prev){prev=q[i];v[j]=q[i];perm(j+1,used|1<<i);}
 }
 perm(0,0);
 const fac=x=>x===0?1:x*fac(x-1), mul={};
 for(const x of q)mul[x]=(mul[x]??0)+1;
 if(total!==fac(9)/Object.values(mul).reduce((s,x)=>s*fac(x),1))throw Error('roster');
 return {shape,sizes,need,total,yes,pass,fail};
}

function literal(v,sizes){
 let best=0, count=0;
 function select(j,chosen){
  if(j<4){for(let i=0;i<9;i++)if(v[i]===sizes[j]&&!chosen.includes(i))select(j+1,chosen.concat(i));return;}
  const ix=v.map((x,i)=>i).filter(i=>v[i]&&!chosen.includes(i));
  for(let w=0;w<3**ix.length;w++){
   const W=[];
   for(let j=0;j<ix.length;j++){
    const i=ix[j], p=Math.floor(w/3**j)%3;
    for(let k=0;k<v[i];k++)W.push([i,(p+k)%3]);
   }
   let successes=0;
   for(let p=0;p<3;p++)for(let q=0;q<3;q++){
     const vals=W.slice();
     for(let j=0;j<4;j++){
      const i=chosen[j], c=(j<2?p:q)+(j%2);
      for(let k=0;k<v[i];k++)vals.push([i,(c+k)%3]);
     }
     if(vals.length!==34)throw Error('actual dimension');
     const h=Array(9).fill(0);
     for(const [i,c] of vals)sig[i].forEach((x,r)=>h[3*r+(c+3-x)%3]++);
     if(h.every((x,i)=>x>=11-Math.floor(i/3)&&x<=12+Math.floor(i/3)))successes++;
     count++;
   }
   best=Math.max(best,successes);
  }
 }
 select(0,[]);return [best,count];
}

const expected=[[30240,30024],[15120,10800],[15120,12636],[15120,12636],[15120,12636],[15120,12636],[15120,10800],[15120,14148],[15120,6480],[15120,12636],[15120,10800],[30240,24084]], witnessExpected=[[9,6],[9,7],[9,7],[9,7],[9,7],[9,7],[9,7],[9,6],[9,6],[9,7],[9,7],[9,7]];

for(const [i,r] of rows.entries()){
 const x=count(r),[all,yes]=expected[i];
 if(x.total!==all||x.yes!==yes)throw Error('recorded census mismatch');
 const A=literal(x.pass,x.sizes),B=literal(x.fail,x.sizes);
 if([A[0],B[0]].join()!==witnessExpected[i].join()||!(A[0]>=x.need&&B[0]<x.need))throw Error('actual literal witness');
 console.log([i+1,x.shape.join(),x.sizes.join(),x.need,x.total,x.yes,A[0],B[0]].join('\t'));
}
console.log('phaseStats',JSON.stringify(phaseStats));
