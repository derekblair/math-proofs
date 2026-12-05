'use strict';
const assert=require('node:assert/strict');
const pop=x=>{let p=0;for(;x;x&=x-1)p++;return p;};
function independent(A,m){return A.every((v,i)=>!(m>>i&1)||!(v&m));}
function masks(n,k){const out=[];for(let i=0;i<1<<n;i++)if(pop(i)===k)out.push(i);return out;}
function colors(A){
 let c=A.map(pop),prev=-1;
 while(true){
  const sig=A.map((v,i)=>[c[i],...c.filter((_,j)=>v>>j&1).sort((a,b)=>a-b)].join(','));
  const uni=[...new Set(sig)].sort();
  c=sig.map(s=>uni.indexOf(s));
  if(uni.length===prev)return [uni.join(';')+'|'+c.slice().sort((a,b)=>a-b).join(','),c];
  prev=uni.length;
 }
}
function equivalent(A,B,ca,cb){
 const n=A.length, image=Array(n).fill(-1);let used=0;
 function rec(left){
  if(left===0)return true;
  let q=-1, choices=0,best=Infinity;
  for(let i=0;i<n;i++)if(image[i]<0){
   let cmp=0;
   for(let j=0;j<n;j++)if(cb[j]===ca[i]&&!(used>>j&1)){
    let ok=true;
    for(let k=0;k<n;k++)if(image[k]>=0&&((A[i]>>k&1)!==(B[j]>>image[k]&1))){ok=false;break;}
    if(ok)cmp|=1<<j;
   }
   const count=pop(cmp);if(count===0)return false;
   if(count<best){best=count;choices=cmp;q=i;if(best===1)break;}
  }
  for(let s=choices;s;s&=s-1){
   const bit=s&-s,j=31-Math.clz32(bit);
   image[q]=j;used|=bit;
   if(rec(left-1))return true;
   image[q]=-1;used^=bit;
  }
  return false;
 }
 return rec(n);
}
function atlas(limit){
 const out=[[[]]];
 for(let size=1;size<=limit;size++){
  const buckets=new Map(),next=[];
  const f=masks(size-1,4);
  for(const A of out[size-1]){
   const I4=f.filter(m=>independent(A,m));
   const d=A.map(pop);
   for(let N=0;N<1<<(size-1);N++){
    if(!independent(A,N))continue;
    const G=A.map((v,i)=>v|((N>>i&1)<<(size-1))).concat(N);
    const [key,c]=colors(G);
    let b=buckets.get(key);if(!b){b=[];buckets.set(key,b);}
    if(b.some(([H,h])=>equivalent(G,H,c,h)))continue;
    b.push([G,c]);next.push(G);
   }
  }
  out.push(next);
 }
 return out;
}
const bonusAt=[0,0,3,6,12,18,25,32,43,54];
const minPenalty=[17,24,34,44,57,70,84,98,116,134];
for(let h=0;h<10;h++)assert.equal(bonusAt[h],Math.min(...minPenalty.map((x,j)=>j>=h?x-17-7*j:Infinity)));
const G=atlas(9);
assert.deepEqual(G.map(L=>L.length),[1,1,2,3,7,14,38,107,410,1897]);

const J4=masks(12,4),profiles={},cache=new Map();
function badColorability(a,F) {
 const V=Array.from({length:12},(_,i)=>i).filter(i=>F>>i&1);
 const L=V.map(i=>V.reduce((m,j,h)=>m|((a[i]>>j&1)<<h),0));
 const [key,c]=colors(L);let B=cache.get(key);if(!B){B=[];cache.set(key,B);}
 for(const [H,h,r] of B)if(equivalent(L,H,c,h))return r;
 const E=[];for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++)if(L[i]>>j&1)E.push((1<<i)|(1<<j));
 const result=E.length>0&&hasUnsat(E,L.length);
 B.push([L,c,result]);return result;
}
function hasUnsat(E,n){
 const k=E.length,N=1<<k,full=N-1;
 const clauses=Array.from({length:1<<n},(_,x)=>{let R=0,B=0;E.forEach((e,i)=>{if((x&e)===e)R|=1<<i;if(!(x&e))B|=1<<i;});return [R,B];});
 for(let x=0;x<N/2;x++){if(!clauses.some(([r,b])=>!(r&x)&&!(b&(full^x))))return true;}
 return false;
}



function bip(A){const c=Array(A.length).fill(0);for(let p=0;p<c.length;p++)if(!c[p]){c[p]=1;const q=[p];for(let k=0;k<q.length;k++){const i=q[k];for(let j=0;j<A.length;j++)if(A[i]>>j&1){if(c[i]===c[j])return false;if(!c[j]){c[j]=-c[i];q.push(j);}}}}return true;}
const pos=m=>Array.from({length:12},(_,i)=>i).filter(i=>m>>i&1);
const by={};
for(const A of G[9]){
 const d=A.map(pop),hi=d.findIndex(x=>x>=5);
 if(hi===-1||d.filter(x=>x>=5).length!==1||d.some(x=>x<2)||bip(A))continue;
 if(!badColorability(A.concat([0,0,0]),511))continue;
 (by[d[hi]]??=[]).push([A,hi]);
}

const ord=[];
for(let n=0;n<=8;n++)for(const A of G[n]){
 if(badColorability(A.concat(Array(12-n).fill(0)),(1<<n)-1)){assert.equal(n,8);ord.push(A);}
}
assert.equal(ord.length,7);
for(const T of ord){
 const d=T.map(pop),lo=pos(d.reduce((m,x,i)=>m|(x===2?1<<i:0),0)),hi=pos(d.reduce((m,x,i)=>m|(x===4?1<<i:0),0));
 assert(d.every(x=>x>=2&&x<=4));assert(lo.length%2===0);
 assert(hi.length===0||hi.length===2);
 if(hi.length){
  const [x,y]=hi;assert(!(T[x]>>y&1));
  const low=pos(T[x]&T[y]);assert.equal(low.length,2);assert(low.every(z=>d[z]===2));
 }else if(lo.length===2)assert(!(T[lo[0]]>>lo[1]&1));
 console.log('ordinary link',T.join(','));
}
assert.deepEqual(Object.keys(by),['5']);assert.equal(by[5].length,5);
for(const [L,center] of by[5]){
 let d=L.map(pop),nbr=pos(L[center]);
 assert(nbr.every(i=>d[i]===2||d[i]===3));
 assert(nbr.filter(i=>d[i]===2).length>=2);
 console.log('over-four special link',center,L.join(','));
}
console.log('triangle-free unlabeled through nine',G.map(x=>x.length).join(','));
console.log('PASS universal adjacent two-degree-nine local inputs');

