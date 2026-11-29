'use strict';
const views=4, masks=Array.from({length:views},()=>Array(16).fill(0n)), secrets=Array(4).fill(0n);
for(let x=0;x<128;x++){
 const bit=i=>(x>>i)&1;
 const [s,t,u,v,a,b,c]=Array.from({length:7},(_,i)=>bit(i));
 const observed=[u+2*b, v+2*c, (u^s)+2*(a^t), (v^s)+2*(b^t)];
 const id=1n<<BigInt(x);secrets[s+2*t]|=id;
 observed.forEach((vv,i)=>{for(let f=0;f<16;f++)if((f>>vv)&1)masks[i][f]|=id;});
}
function pop(x){let n=0;while(x){x&=x-1n;n++;}return n}
let cache=new Map;
function dp(W,Q){
 if(!W)return 0;
 const key=W.toString(16)+':'+Q;
 if(cache.has(key))return cache.get(key);
 let ans=Math.max(...secrets.map(s=>pop(s&W)));
 for(let i=0;i<4;i++)if(Q>>i&1){
  for(let f=1;f<8;f++){
   const Y=W&masks[i][f], Z=W^Y;
   const v=dp(Y,Q^(1<<i))+dp(Z,Q^(1<<i));
   if(v>ans) ans=v;
  }
 }
 cache.set(key,ans);return ans;
}
const W=(1n<<128n)-1n;
const optimum=dp(W,15);
let nonadaptive=0, fn=null;
for(let f0=0;f0<8;f0++)for(let f1=0;f1<8;f1++)
 for(let f2=0;f2<8;f2++)for(let f3=0;f3<8;f3++){
  const choice=[f0,f1,f2,f3];
  let worlds=[W];
  for(let i=0;i<4;i++)worlds=worlds.flatMap(X=>[X&masks[i][choice[i]],X&~masks[i][choice[i]]]);
  const z=worlds.reduce((a,S)=>a+Math.max(...secrets.map(t=>pop(t&S))),0);
  if(z>nonadaptive){nonadaptive=z;fn=choice;}
}
function chronological(W,next){
 if(!W)return 0;
 if(next===4)return Math.max(...secrets.map(s=>pop(s&W)));
 const K=W.toString(16)+':'+next;
 if(chronoMemo.has(K))return chronoMemo.get(K);
 const i=[2,0,3,1][next];
 let best=chronological(W,next+1); // skip this response
 for(let f=1;f<8;f++){
  const Y=W&masks[i][f];
  best=Math.max(best,chronological(Y,next+1)+chronological(W^Y,next+1));
 }
 chronoMemo.set(K,best); return best;
}
const chronoMemo=new Map, chronologicalOptimum=chronological(W,0);
if(optimum!==80 || chronologicalOptimum!==80 || nonadaptive!==64)
 throw Error('synthetic optimum mismatch');
console.log(JSON.stringify({optimum,chronologicalOptimum,nonadaptive,worlds:128,unrestrictedStates:cache.size,chronoStates:chronoMemo.size}));
