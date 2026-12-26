import assert from 'node:assert/strict';
const pop=x=>x.toString(2).replaceAll("0","").length;
function match(a,mask=(1<<a.length)-1,memo=new Map()){
 if(!mask)return 0;if(memo.has(mask))return memo.get(mask);
 const t=mask&-mask,i=Math.log2(t), rest=mask^t;
 let ans=match(a,rest,memo);
 for(let v=a[i]&rest;v;v&=v-1)ans=Math.max(ans,1+match(a,rest^(v&-v),memo));
 memo.set(mask,ans);return ans;
}
function shape(a,mask){let c=0,deg0=0,nontriv=0,edge=0,leaves=0;
 for(let z=mask;z;z&=z-1){let i=Math.log2(z&-z),nb=a[i]&mask;edge+=pop(nb);if(!nb)deg0++;let l=0;
  for(let v=nb;v;v&=v-1)if(pop(a[Math.log2(v&-v)]&mask)===1)l++;
  leaves=Math.max(leaves,l);
 }
 for(let unseen=mask;unseen;){let seen=unseen&-unseen;
  for(;;){let more=seen;for(let q=seen;q;q&=q-1)more|=a[Math.log2(q&-q)]&mask;if(seen===more)break;seen=more;}
  unseen&=~seen;c++;if(pop(seen)>1)nontriv++;
 }
 return {forest:edge/2===pop(mask)-c,c,deg0,nontriv,leaves};
}
function g(a){const d=new Uint8Array(1<<a.length);for(let s=d.length-1;s>=0;s--)for(const m of a)if((s|m)!==s)d[s]=Math.max(d[s],1+d[s|m]);return d[0];}
let forests=0,hosts=0,certs=0,emptyCores=0;
for(let n=1;n<=6;n++){
 const E=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)E.push([i,j]);
 const all=(1<<n)-1;
 for(let D=0;D<1<<E.length;D++){const A=Array(n).fill(0);
  for(let b=D;b;b&=b-1){const [i,j]=E[Math.log2(b&-b)];A[i]|=1<<j;A[j]|=1<<i;}
  const f=shape(A,all);
  if(f.forest){const q=match(A);assert(n-f.deg0<=(Math.max(1,f.leaves)+2)*q-f.nontriv);assert.equal(g(A),2*q);forests++;}
  if(A.some((row,i)=>pop(row)<2||A.slice(i+1).some(t=>pop(row&t)>1)))continue;
  hosts++;
  const gr=g(A), memo=new Map();
  for(let s=1;s<=all;s++){const k=pop(s), rem=all^s, f=shape(A,rem);
   if(!f.forest)continue;
   const q=match(A,rem,memo);
   assert(f.deg0<=k*(k-1)/2&&f.leaves<=k&&gr>=2*q);
   assert(n<=(k+2)*q+k*(k+1)/2-f.nontriv);certs++;
   if(k===1){assert(n<=3*q);if(gr===2*q+2){assert((q+2)*(q+3)/2-n>=3);emptyCores++;}}
  }
 }
}
const eq=[];
for(let q=2;q<=5;q++){
 const a=Array(3*q).fill(0),z=3*q-1;
 const edge=(i,j)=>{a[i]|=1<<j;a[j]|=1<<i;};
 for(let i=0;i<q;i++){edge(i,q+i);edge(z,q+i);if(i){const w=2*q+i-1;edge(i-1,w);edge(i,w);}}
 assert(a.every((r,i)=>pop(r)>=2&&a.slice(i+1).every(t=>pop(r&t)<=1)));
 assert.equal(match(a,(1<<z)-1),q);
 eq.push([a.length,g(a)]);
}
console.log({forests,hosts,certs,emptyCores,eq});
