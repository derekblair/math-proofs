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
    if(pop(N)>4||!independent(A,N)||d.some((a,j)=>a===4&&(N>>j&1))||I4.some(i=>!(i&N)))continue;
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
const G=atlas(12);
assert.deepEqual(G.map(L=>L.length),[1,1,2,3,7,13,32,71,179,290,313,105,12]);
console.log('ATLAS',JSON.stringify(G.map(L=>L.length)));
const results=[],J4=masks(12,4);for(const [f,lam] of [[10,2],[11,2],[12,2],[12,4]]){
 const out=new Map();let cases=0,res=[];for(let n=f;n<=12;n++)for(const word of G[n]){
  const A=word.concat(Array(12-n).fill(0)),g=word.join(','),deg=A.map(pop);
  if(deg.slice(0,n).some((d,i)=>d===0||d>4||A.some((v,j)=>(A[i]>>j&1)&&(v&A[i]))))continue;
  for(const F of masks(n,f)){
   if(A.some((v,i)=>(F>>i&1)&&pop(v&F)<2))continue;
   const E=4095^F;
   for(let X=E;;X=(X-1)&E){
    const S=F|X,p=1+pop(S)-4,q=31-p;
    cases++;
    let best=1e9, wit=null; 
    for(const J of J4)if((J&F)===J&&independent(A,J)){
      let KD=0,MS=0,bonus=0,wh=0;
      for(let i=0;i<12;i++){
        if(J>>i&1){KD+=pop(A[i]&(S^J));bonus+=[0,0,3,6,12][deg[i]];wh+=deg[i];}
        else if(S>>i&1)MS+=4-deg[i];
      }
      const H=Math.max(wh,5*p-35+KD+MS-lam);
      const E=Math.floor((1166-7*q-H)/2), slack=(33*E-15794)-(17*q+7*H+bonus);
      if(slack<best){best=slack;wit=[J,p,H,KD,MS];}
    }
    if(best>=0){out.set(g,(out.get(g)||0)+1);if(res.length<14)res.push([g,n,F,X,best,wit]);}
    if(!X)break;
   }
  }
 }
 results.push([f,lam,cases,[...out],res]);
}
assert.deepEqual(results.map(row=>row.slice(0,4)),[[10,2,7584,[]],[11,2,498,[]],[12,2,12,[]],[12,4,12,[]]]);
console.log('DOMINANT',JSON.stringify(results.map(row=>row.slice(0,4))));

const pair=[17,24,34,44,57,70,84,98,116,134];
for(const c of [2,3,4])for(let h=c;h<pair.length;h++)assert(pair[h]-17-7*h>=[0,0,3,6,12][c]);
const rows=[];
for(const p of [6,7,8,9]){
 const k=31-p;
 const H=Math.max(11,5*p-24), bonus=21;
 const a=17*k+7*H+bonus, u=33*Math.floor((1166-7*k-H)/2)-15794;
 assert(a>u);rows.push([p,k,H,a,u]);
}
console.log('NONDOMINANT',JSON.stringify(rows));
console.log('SUPPORT31-ISOMORPHIC-ATLAS-PASS');
