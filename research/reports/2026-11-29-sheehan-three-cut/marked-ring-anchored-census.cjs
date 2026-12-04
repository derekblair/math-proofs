const assert=require('node:assert/strict');
const bit=x=>x&-x,idx=x=>31-Math.clz32(x);
function pop(x){let k=0;while(x){k++;x^=bit(x);}return k;}
function setup(w){
 const n=w.length,m=n/3,F=(1<<n)-1,rot=x=>((x<<1)&F)|(x>>>(n-1)),L=Array.from({length:m},()=>[]),M=Array(m).fill(0);
 for(let i=0;i<n;i++){L[w[i]].push(i);M[w[i]]|=1<<i;}
 let prev=Array.from({length:n},(_,i)=>(i+n-1)%n),next=Array.from({length:n},(_,i)=>(i+1)%n);
 const E=Array.from({length:m},()=>Array.from({length:m},()=>[]));
 for(let i=0;i<n;i++){const a=w[i],b=w[next[i]];E[a][b].push(1<<i);if(a!==b)E[b][a].push(1<<i);}
 function cycle(X,known=false){
  const Y=rot(X),sp=X^Y, absent=X&Y;
  if(absent&rot(absent))return false; 
  let length=n-pop(absent);
  for(let i=0;i<m;i++){const z=sp&M[i];if(z){if(!known&&(pop(z)&1))return false;length++;}else if(absent&M[i])return false;}
  if(length<3)return false;
  const start=idx(bit(F^absent));let i=start,from=-1,k=0;
  do{
   let j=-1;
   if(i<n){
     if(!(Y>>i&1)&&prev[i]!==from)j=prev[i];
     else if(!(X>>i&1)&&next[i]!==from)j=next[i];
     else if(sp>>i&1)j=n+w[i];
   }else for(const h of L[i-n])if(h!==from&&(sp>>h&1)){j=h;break;}
   if(j<0)return false;
   from=i;i=j;k++;if(k>length)return false;
  }while(i!==start);
  return k===length;
 }
 const options=L.map(([a,b,c])=>[0,((1<<b)-1)^((1<<a)-1),((1<<c)-1)^((1<<a)-1),((1<<c)-1)^((1<<b)-1)]);
 return {n,m,F,w,E,cycle,options};
}
function hit(edges,used=0,depth=3){
 let best=0,bs=1e9;
 for(const x of edges)if(!(x&used)){const p=pop(x);if(p<bs){best=x;bs=p;}}
 if(!best)return used;if(!depth)return -1;
 while(best){const b=bit(best);best^=b;const t=hit(edges,used|b,depth-1);if(t>=0)return t;}
 return -1;
}
function solve(w,quick=true,full=false){
 const {n,m,F,E,cycle,options}=setup(w);let edges=[],dis=0,numDis=0,discard=0,min=n+1,seen=new Set(),fast=false;
 function add(X,known=false){
   if(!X||seen.has(X))return false;
   if(!full&&edges.some(z=>(z&X)===z))return false;
   if(!cycle(X,known))return false;
   seen.add(X);min=Math.min(min,pop(X));
   if(full)edges.push(X);else {edges=edges.filter(z=>(z&X)!==X);edges.push(X);}
   if(!(dis&X)){dis|=X;numDis++;}
   return !full&&(numDis>=4||(edges.length>=4&&hit(edges)<0));
 }
 if(quick&&!full){
  for(let a=0;a<m;a++)for(const X of E[a][a])if(add(X,true))return {edges,hit:-1,min,mode:1};
  for(let a=0;a<m;a++)for(let b=a+1;b<m;b++){
   const e=E[a][b];for(let i=0;i<e.length;i++)for(let j=i+1;j<e.length;j++)if(add(e[i]|e[j],true))return {edges,hit:-1,min,mode:2};
  }
  for(let a=0;a<m;a++)for(let b=a+1;b<m;b++)for(let c=b+1;c<m;c++)
    for(const i of E[a][b])for(const j of E[b][c])for(const k of E[c][a])if(add(i|j|k,true))return {edges,hit:-1,min,mode:3};
 }
 function dfs(i,X){
  if(i===m)return add(X,true)||add(F^X,true);
  for(let j=0;j<4;j++)if(dfs(i+1,X^options[i][j]))return true;
  return false;
 }
 if(dfs(0,0))return {edges,hit:-1,min,mode:4};
 return {edges,hit:hit(edges),min,mode:5};
}
function canon(w){
 const map=new Map();let z=0;return w.map(x=>{if(!map.has(x))map.set(x,z++);return map.get(x);});
}
function cyclic(w){
 let a=canon(w),best=a.join(',');
 for(let j=0;j<w.length;j++)for(const d of [1,-1]){
    const b=canon(w.map((_,k)=>w[(j+d*k+w.length)%w.length])).join(',');
    if(b<best)return false;
 }
 return true;
}
function* partitions(n){
 const w=Array(n).fill(-1); 
 function* go(j){
   const a=w.indexOf(-1);if(a<0){yield w;return;}
   w[a]=j;
   for(let b=a+1;b<n;b++)if(w[b]<0){w[b]=j;
     for(let c=b+1;c<n;c++)if(w[c]<0){w[c]=j;yield* go(j+1);w[c]=-1;}w[b]=-1;}
   w[a]=-1;
 }
 yield* go(0);
}

function anchored(n){
 const w=Array(n).fill(-1), F=(1<<n)-1;
 let a0=0,b0=0,c=0;
 const hist=[0,0,0,0,0,0];
 function go(j,z){
   if(z===F){
      const y=solve(w);c++;hist[y.mode]++;
      if(y.hit>=0){console.log("OBSTRUCTION",w,y);process.exit(5);}
      return;
   }
   const a=idx(bit(F^z)),aBit=1<<a,rest=(F^z)^aBit;
   for(let bb=rest;bb;bb^=bit(bb)){
      const bBit=bit(bb),b=idx(bBit);
      for(let cc=bb^bBit;cc;cc^=bit(cc)){
        const cBit=bit(cc),h=idx(cBit),u=b-a,v=h-b,t=n-h+a;
        const x=Math.min(u,v,t),y=n-Math.max(u,v,t);
        if(x<a0||(x===a0&&y<b0))continue;
        w[a]=w[b]=w[h]=j;go(j+1,z|aBit|bBit|cBit);
      }
   }
 }
 for(let a=1;a<n;a++)for(let b=a+1;b<n;b++){
    if(a>b-a||b-a>n-b)continue;
    a0=a;b0=b;w[0]=w[a]=w[b]=0;
    go(1,1|(1<<a)|(1<<b));
    if(n>=18)console.log({anchor:[a,b],c});
 }
 console.log({n,c,hist});
}
for(const n of [6,9,12,15,18])anchored(n);
