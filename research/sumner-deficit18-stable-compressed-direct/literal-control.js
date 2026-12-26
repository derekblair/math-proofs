
const M=16,R=[0n,1n], W=[1n];
function E(A,L){
 const X=[1n];
 for(let j=1;j<=L;j++){
  let t=0n;
  for(let k=1;k<=j;k++){
   let s=0n;
   for(let b=1;b<=k;b++)if(k%b===0)s+=BigInt(b)*(A[b]||0n);
   t+=s*X[j-k];
  }
  if(t%BigInt(j))throw Error("Euler");
  X[j]=t/BigInt(j);
 }
 return X;
}
for(let b=2;b<=16;b++)R[b]=E(R.map(x=>2n*x),b-1)[b-1];
const O=E(R,M);
function choose(n,k){let z=1n;for(let i=1;i<=k;i++)z=z*(n+BigInt(i)-1n)/BigInt(i);return z;}
function cap(b,L){
 if(b<=2)return b;
 if(L===2)return b+Number([3,5,7].includes(b));
 if(L===3&&b>=5)return b+1;
 const u=b===16&&L<14?31:2*b-2;
 return Math.min(u,Math.floor(1.5*(b+L)-2));
}
const Ct=Array.from({length:17},()=>[]);
let id=0;const singleton={id:id++,b:1,l:1,s:0,w:1n,profiles:[{L:[],negative:1n}]};
Ct[1]=[singleton];
const negative=Array.from({length:17},()=>new Map());
negative[0].set("0,0",1n);
function add(map,key,value){map.set(key,(map.get(key)||0n)+value);}
function record(T){
 for(let h=M;h>=T.b;h--)for(let k=1;k*T.b<=h;k++){
  for(const [key,z] of negative[h-k*T.b]){
   const [l,q]=key.split(",").map(Number);
   add(negative[h],l+k*T.l+","+Math.min(2,q+k),z*choose(T.w,k));
  }
 }
}
record(singleton);
function multi(m,pool,accept){
 function f(rem,start,L,n,leaves,w){
  if(!rem){accept(L,n,leaves,w);return;}
  for(let j=start;j<pool.length;j++){
   const x=pool[j];if(x.b>rem)break;
   for(let k=1;k*x.b<=rem;k++){
    L.push([x,k]);f(rem-k*x.b,j+1,L,n+k,leaves+x.l*k,w*choose(x.w,k));L.pop();
   }
  }
 }
 f(m,0,[],0,0,1n);
}
const profileNumbers=[];
for(let b=2;b<=16;b++){
 const groups=new Map(), pool=Ct.slice(1,b).flat();
 for(let t=0;t<b;t++)multi(t,pool,(L,n,l,w)=>{
  for(const [key,z] of negative[b-1-t]){
   const [other,degree]=key.split(",").map(Number), count=n+degree, leaves=l+other;
   const s=cap(b,leaves+Number(count===1))-b;
   const k=leaves+","+s;
   if(!groups.has(k))groups.set(k,{id:id++,b,l:leaves,s,w:0n,profiles:[]});
   const g=groups.get(k);g.w+=w*z;
   g.profiles.push({L:L.slice(),negative:z});
  }
 });
 Ct[b]=[...groups.values()];
 const count=Ct[b].reduce((a,g)=>a+g.w,0n), all=Ct[b].reduce((a,g)=>a+g.profiles.length,0);
 if(count!==R[b])throw Error("Rooted type count mismatch "+b);
 for(const g of Ct[b])record(g);
 profileNumbers.push([b,Ct[b].length,all]);
 if(typeof report==="function"&&b%2===0)report({b,types:Ct[b].length,all});
}
function queue(J,N){
 let P=0;
 for(const [b,z] of J.slice().sort((a,b)=>b[1]-a[1])){
  P+=b;if(2*P+z>2*N)return false;
 }
 return true;
}
function jobs(L,depth){
 return L.flatMap(([T,k])=>Array.from({length:k},()=>[T.b,2*T.s-depth]));
}
const rightNorm=J=>J.map(([b,z])=>100*b+z).sort((a,b)=>a-b).join(",");
const memo=new Map();
function noArm(T,d,R0){
 const key=T.id+"/"+d+"/"+rightNorm(R0);
 if(memo.has(key))return memo.get(key);
 let off=0n;
 for(const p of T.profiles){
  const J=[...R0,...jobs(p.L,d)];
  if(queue(J,J.reduce((a,v)=>a+v[0],0)))continue;
  let z=p.negative,index=R0.length;
  for(const [q,k] of p.L){
   const child=noArm(q,d+1,[...J.slice(0,index),...J.slice(index+1)]);
   z*=choose(child,k);
   if(z===0n)break;
   index+=k;
  }
  off+=z;
 }
 if(off>T.w)throw Error("Profile count exceeds roster");
 memo.set(key,off);return off;
}

const rooted=Array.from({length:10},()=>[]);
rooted[1]=[{b:1,l:1,s:0,k:"()",C:[]}];
function words(r,P,i,A,accept){
 if(!r){accept(A);return;}
 for(let j=i;j<P.length;j++){
  if(P[j].B.b>r)break;
  A.push(P[j]);words(r-P[j].B.b,P,j,A,accept);A.pop();
 }
}
for(let n=2;n<=9;n++){
 const P=rooted.slice(1,n).flatMap(L=>L.flatMap(B=>["+","-"].map(d=>({B,d}))));
 words(n-1,P,0,[],A=>{
  const l=A.reduce((a,x)=>a+x.B.l,0), s=cap(n,l+Number(A.length===1))-n;
  rooted[n].push({b:n,l,s,k:"("+A.map(x=>x.d+x.B.k).sort().join("")+")",C:A.filter(x=>x.d==="+").map(x=>x.B)});
 });
 if(BigInt(rooted[n].length)!==R[n]||new Set(rooted[n].map(x=>x.k)).size!==rooted[n].length)throw Error("Literal rooted roster");
}
function good(B,depth,J){
 const K=[...J,...B.C.map(x=>[x.b,2*x.s-depth])];
 if(queue(K,K.reduce((a,x)=>a+x[0],0)))return true;
 return B.C.some((x,k)=>good(x,depth+1,K.filter((_,i)=>i!==J.length+k)));
}
const ledgers={};
for(const t of [8,9]){
 let raw=0n,fit=0n,arm=0n,left=0n,off=0n;
 words(t,rooted.slice(1,t+1).flat().map(B=>({B,d:"+"})),0,[],A=>{
  raw++;
  const J=[[1,0],...A.map(({B})=>[B.b,2*B.s])];
  if(queue(J,t+1)){fit++;return;}
  if(A.some(({B},i)=>good(B,1,J.filter((_,k)=>k!==i+1)))){arm++;return;}
  left++;
 });
 multi(t,Ct.slice(1,t+1).flat(),(L,n,l,w)=>{
  const J=[[1,0],...jobs(L,0)];
  if(queue(J,t+1))return;
  let z=1n,i=1;
  for(const [q,k] of L){z*=choose(noArm(q,1,J.filter((_,j)=>j!==i)),k);i+=k;}
  off+=z;
 });
 if(raw!==O[t]||fit+arm+left!==raw||left!==off)throw Error("Leaf-refined DP versus literal count");
 ledgers[t]={raw,fit,arm,left};
}
console.log(JSON.stringify(ledgers,(_,x)=>typeof x==="bigint"?String(x):x));
