"use strict";
const assert=require("node:assert/strict"),n=37,K=38,k=12;
const C=Array.from({length:K},(_,i)=>Array(i+1).fill(1n));for(let i=2;i<K;i++)for(let j=1;j<i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];
const M=(n,a,b)=>C[n][a]*C[n-a][b];
const laws=new Map();
function pool(s,p){return Array.from({length:3},(_,i)=>Math.floor(s/3)+ +((i-p+3)%3<s%3));}
function bank(s){
 if(laws.has(s))return laws.get(s);
 const p=pool(s,0),total=M(s,p[0],p[1]),seen=new Map();
 for(let a=0;a<=s;a++)for(let b=0;b<=s-a;b++){
  const c=s-a-b,W=Array(K*K).fill(0n);
  for(let i=0;i<=Math.min(a,p[0]);i++)for(let j=0;j<=Math.min(a-i,p[1]);j++){
   const l=a-i-j;if(l>p[2])continue;
   for(let x=0;x<=Math.min(b,p[0]-i);x++)for(let y=0;y<=Math.min(b-x,p[1]-j);y++){
    const z=b-x-y;if(z>p[2]-l)continue;
    W[(i+y+p[2]-l-z)*K+j+z+p[0]-i-x]+=M(a,i,j)*M(b,x,y)*M(c,p[0]-i-x,p[1]-j-y);
   }
  }
  assert.equal(W.reduce((a,b)=>a+b,0n),total);
  seen.set(W.join(","),W.map((v,i)=>[Math.floor(i/K),i%K,v]).filter(([, ,v])=>v));
 }
 const x=[total,[...seen.values()]];laws.set(s,x);return x;
}
function bad(i,j,r){const t=n-i-j;return +(Math.min(i,j,t)<k+1-r||Math.max(i,j,t)>k+r);}
function bound(shape,r){
 let acc=Array.from({length:K*K},(_,z)=>BigInt(bad(Math.floor(z/K),z%K,r))),len=n,den=1n;
 for(const s of [...shape].reverse()){
  const [m,R]=bank(s),out=Array(K*K).fill(0n);
  for(let i=0;i<=len-s;i++)for(let j=0;j<=len-s-i;j++)for(const vs of R){
   let w=0n;for(const [z,t,v] of vs)w+=v*acc[(i+z)*K+j+t];
   if(w>out[i*K+j])out[i*K+j]=w;
  }
  acc=out;len-=s;den*=m;
 }
 return [acc[0],den];
}
function* parts(t,g,min=1,p=[]){if(!t){yield p;return;}if(!g)return;for(let i=min;i<=t;i++)yield* parts(t-i,g-1,i,[...p,i]);}
function early(shape,labels){
 const h=Array.from({length:3},()=>[0,0,0]);
 function search(j){
  if(j===shape.length)return h[0].join(',')==='13,12,12'&&h.slice(1).every((v,i)=>v.every(u=>u>=11-i&&u<=14+i));
  const t=[0,labels[j]%3,Math.floor(labels[j]/3)];
  for(let a=0;a<3;a++){
   const p=pool(shape[j],a);
   for(let i=0;i<3;i++)for(let y=0;y<3;y++)h[i][y]+=p[(y+t[i])%3];
   const found=search(j+1);
   for(let i=0;i<3;i++)for(let y=0;y<3;y++)h[i][y]-=p[(y+t[i])%3];
   if(found)return true;
  }
  return false;
 }
 return search(0);
}
let yes=0,no=0,prefix=0,failed=[];
for(const shape of parts(n,3)){
 const labels=[];
 function test(){
  if(labels.length===shape.length){assert(early(shape,labels));prefix++;return;}
  for(let i=0;i<9;i++)if(!labels.includes(i)){labels.push(i);test();labels.pop();}
 }
 test();
 const results=[4,5,6].map(i=>bound(shape,i)),D=results[0][1],N=results.reduce((x,z)=>x+z[0],0n);
 if(N<D)yes++;else{no++;failed.push(shape.join('+'));}
}
assert.deepEqual([yes,no,prefix,failed],[132,1,58761,['11+13+13']]);
console.log({yes,no,prefix,failed});
const cap=bank(11)[0]*bank(13)[0]**2n;assert(cap<(1n<<53n));
const best=[];
for(const r of [4,5,6]){
 let cur=Number(cap);
 for(const last of [11,13]){
  const a=last===11?13:11,b=13,[,A]=bank(a),[,B]=bank(b),[,Z]=bank(last),V=Array(K*K).fill(0);
  for(let i=0;i<=n-last;i++)for(let j=0;j<=n-last-i;j++)for(const R of Z){
   let v=0;for(const [x,y,w]of R)if(bad(i+x,j+y,r))v+=Number(w);
   if(v>V[i*K+j])V[i*K+j]=v;
  }
  let worst=0;
  for(const x of A)for(const y of B){
   let v=0;for(const [i,j,u]of x)for(const [p,q,w]of y)v+=Number(u)*Number(w)*V[(i+p)*K+j+q];
   assert(Number.isSafeInteger(v)&&v<=Number(cap));if(v>worst)worst=v;
  }
  cur=Math.min(cur,worst);
 }
 best.push(cur);
}
const total=best.reduce((a,b)=>a+b,0);
assert.deepEqual(best,[47591021705543,26245450083711,12781658210181]);assert(BigInt(total)<cap);
console.log(JSON.stringify({best,total,cap:String(cap),pass:BigInt(total)<cap}));
