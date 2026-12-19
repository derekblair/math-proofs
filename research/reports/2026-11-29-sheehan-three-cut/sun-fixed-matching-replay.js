"use strict";

function cubicCase(n,cs,deleted){
 const p=i=>i,v=i=>n+i,prev=i=>(i+n-1)%n,deletedSet=new Set(deleted);
 const Z=[];for(let i=0;i<n;i++){if(!deletedSet.has(i))Z.push(p(i));Z.push(v(i))}
 const matching=[];for(const c of cs){let ix=c.findIndex(a=>deletedSet.has(a)),s;
 if(ix===-1)s=c;else s=c.slice(ix+1).concat(c.slice(0,ix));
 for(let j=0;j<s.length;j+=2)matching.push([p(s[j]),p(s[j+1])]);
 }
 for(const i of deleted){let L=[i],j=(i+1)%n;while(!deletedSet.has(j)){L.push(j);j=(j+1)%n}
 for(let k=1;k+1<L.length;k+=2)matching.push([v(L[k]),v(L[k+1])])}
 const A=Z.filter(x=>matching.some(e=>e.includes(x))), k=A.length, index=new Map(A.map((a,i)=>[a,i]));
 let F=new Set,red=[];for(let i=0;i<k;i++){const x=Z.indexOf(A[i]),w=Z.indexOf(A[(i+1)%k]);red.push([i,(i+1)%k]);if((w-x+Z.length)%Z.length>1)F.add(i)}
 const all=[...red,...matching.map(e=>e.map(x=>index.get(x)))];const ed=Array.from({length:k},()=>[]);all.forEach(([a,b],i)=>{ed[a].push([b,i]);ed[b].push([a,i])});
 let co=0,alt=0; const q=[0], pathE=[];
 function dfs(a){if(q.length===k){for(const [b,i]of ed[a])if(b===0&&i!==pathE[0]&&i>pathE[0]){const m=new Set([...pathE,i]);alt++;if([...F].every(x=>m.has(x)))co++}return}
 for(const [b,i]of ed[a])if(!q.includes(b)){q.push(b);pathE.push(i);dfs(b);pathE.pop();q.pop()}}
 dfs(0);
 return {co,alt,A,F:[...F],edges:all,deleted};
}

function scan(n,cs, first=true){
 const mmax=(1<<n)-1,peak=Array.from({length:n},()=>[]),R=Array.from({length:n},(_,i)=>i);
 for(const C of cs)for(let i=0;i<C.length;i++){const x=C[i],y=C[(i+1)%C.length];peak[x].push(y);peak[y].push(x)}
 let count=0,altern=0;
 // Enumerate matchings of the peak F directly and check their covered roster.
 let mm=new Int32Array(n).fill(-1),visited=new Int32Array(n),gen=0;
 function test(m){
  if(!m)return false;
  let L=[];
  if(m===mmax){
   if(n%2)return false;
   L.push(R);
  }else{
   let j=0;while(m>>j&1)j++;
   let a=[];for(let k=1;k<=n;k++){
    let x=(j+k)%n;if(m>>x&1)a.push(x);
    else if(a.length%2)return false;
   }
   L.push(a);
  }
  for(const a of L){
   for(let p=0;p<(m===mmax?2:1);p++){
    const z=a.length;const f=i=>a[(i+z)%z];
    // J joins (last,first),(second,third), ...
    let ID=new Map;for(let i=p;i<z+p;i+=2){const u=f(i-1),v=f(i);ID.set(u,v);ID.set(v,u)}
    gen++;let b=a[0],q=0;for(;visited[b]!==gen;b=ID.get(mm[b])){visited[b]=gen;q++}
    if(q===z/2){count++;if(first)return true}
    altern++;
   }
  }
  return false;
 }
 function go(i,m,skipped){
  if(i===n)return test(m);
  if((m|skipped)>>i&1)return go(i+1,m,skipped);
  if(go(i+1,m,skipped|1<<i))return true;
  for(const j of peak[i])if(j>i&&!((m|skipped)>>j&1)){
   mm[i]=j;mm[j]=i;
   if(go(i+1,m|1<<i|1<<j,skipped))return true;
   mm[i]=mm[j]=-1;
  }
  return false;
 }
 const found=go(0,0,0);return {found,count,altern};
}

const assert=x=>{if(!x)throw Error("failed replay")};
const small=cubicCase(6,[[0,4,2],[1,3,5]],[0,3]);assert(small.co===1&&small.alt===4&&small.F.join(",")==="3,7");
const P=[[7,13,4,11],[0,5,12],[2,8,10],[9,3,6,1]],N=14;
let intervalCount=0;
for(let i=0;i<N;i++)for(let len=2;len<=N;len+=2){
 let I=new Set(Array.from({length:len},(_,j)=>(i+j)%N));intervalCount++;
 const good=P.every(c=>{
  if(c.every(a=>I.has(a)))return c.length%2===0;
  let seen=0;const j=c.findIndex(a=>!I.has(a));
  for(let k=1;k<=c.length;k++)if(I.has(c[(j+k)%c.length]))seen++;else {if(seen%2!==0)return false;seen=0}
  return !seen;
 });
 assert(!good);
}
const positive=scan(N,P,false);assert(positive.count===56);
const tip=[0,1,2,3,4], sun=[0,4,3,2,1,9,8,7,5,6];
const seen=new Set(sun);assert(seen.size===10);
let chords=[];for(let i=0;i<sun.length;i++){
 const a=sun[i],b=sun[(i+1)%sun.length];
 if(a%2!==b%2){assert([1,9].includes(Math.abs(a-b)));continue}
 if(a%2===1){assert([2,8].includes(Math.abs(a-b)));continue}
 assert([4,6].includes(Math.abs(a-b)));chords.push([Math.min(a,b)/2,Math.max(a,b)/2]);
}
assert(chords.map(e=>e.join(",")).sort().join(";")==="0,2;0,3");
console.log({small,intervalCount,positive,useOnly:chords});