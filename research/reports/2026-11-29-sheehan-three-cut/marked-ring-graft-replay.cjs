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
let rng=123;function rnd(m){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return (rng>>>12)%m;}
function randomWord(n){const x=Array.from({length:n},(_,i)=>i% (n/3));for(let i=n-1;i>0;i--){const j=rnd(i+1);[x[i],x[j]]=[x[j],x[i]];}return x;}

function literal(w){
 const n=w.length,m=n/3,g=Array.from({length:n+m},()=>[]),ee=[];
 function e(u,v){ee.push([u,v]);g[u].push(v);g[v].push(u);}
 for(let i=0;i<n;i++)e(i,(i+1)%n);for(let i=0;i<n;i++)e(i,n+w[i]);
 const result=new Set();
 for(let s=0;s<n+m;s++){
   const v=[s];
   function dfs(i,seen){
     for(const z of g[i]){
       if(z===s&&v.length>2&&v[1]<i){
         if(ee.some(([a,b])=>!(seen>>a&1)&&!(seen>>b&1)))continue;
         let omit=(1<<n)-1;
         for(let j=0;j<v.length;j++){
           const a=v[j],b=v[(j+1)%v.length];if(a>=n||b>=n)continue;
           omit^=1<<((a+1)%n===b?a:b);
         }
         if(omit)result.add(omit);
       }else if(z>s&&!(seen>>z&1)){v.push(z);dfs(z,seen|1<<z);v.pop();}
     }
   }
   dfs(s,1<<s);
 }
 return result;
}
let literalWords=0,literalAlternates=0,grafts=0,cutCrossings=0,singletons=0;
for(const n of [6,9,12,15,18])for(let t=0;t<12;t++){
 const w=randomWord(n),A=literal(w),B=solve(w,false,true).edges;
 assert.equal(A.size,B.length);for(const x of B)assert(A.has(x));literalWords++;literalAlternates+=A.size;
}
const hard=literal([5,2,3,0,3,5,4,4,1,0,2,0,5,3,1,4,2,1]);
assert.equal(hard.size,455);assert.equal(Math.min(...[...hard].filter(X=>!(X&76)).map(pop)),4);assert(hard.has(9474));
for(const w of [[0,0,0,1,1,1],[0,0,1,0,1,1],[0,1,0,1,0,1]]){
 const x=[...literal(w)];assert(hit(x,0,3)<0);assert(hit(x,0,4)>=0);
}
function graft(s,na,nb){
 const A=randomWord(na),B=randomWord(nb).map(x=>x+na/3),lenA=Array(s).fill(1),lenB=Array(s).fill(1);
 for(let j=s;j<na;j++)lenA[rnd(s)]++;for(let j=s;j<nb;j++)lenB[rnd(s)]++;
 const w=[],map=[];let a=0,b=0;
 for(let j=0;j<s;j++){
   for(let k=0;k<lenA[j];k++){map.push(w.length);w.push(A[a++]);}
   for(let k=0;k<lenB[j];k++)w.push(B[b++]);
 }
 const n=w.length;let caps=0,marks=0;
 for(let j=0;j<na;j++)if((map[j]+1)%n!==map[(j+1)%na])caps|=1<<j;
 assert.equal(pop(caps),s);
 for(let j=0;j<(na===3?2-s:3-s);j++) {
   let q;do{q=rnd(na);}while((caps|marks)>>q&1);marks|=1<<q;
 }
 const alt=solve(A,false,true).edges.find(X=>!((caps|marks)&X));assert(alt!==undefined);
 let fullAlt=0,fullMarks=0;
 for(let j=0;j<na;j++){if(alt>>j&1)fullAlt|=1<<map[j];if(marks>>j&1)fullMarks|=1<<map[j];}
 for(let j=0;j<n;j++)if((w[j]<na/3)!==(w[(j+1)%n]<na/3)){assert(!(fullAlt>>j&1));cutCrossings++;}
 assert(fullAlt&&!(fullAlt&fullMarks)&&setup(w).cycle(fullAlt,true));grafts++;if(na===3)singletons++;
}
for(const s of [1,2,3])for(let t=0;t<120;t++)graft(s,(t%3===0&&s<3)?3:6,9);
console.log({literalWords,literalAlternates,grafts,cutCrossings,singletons});
