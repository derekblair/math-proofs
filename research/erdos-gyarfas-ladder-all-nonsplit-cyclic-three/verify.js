"use strict";
const assert=require("node:assert/strict");const notice=()=>{};

const mod=(x,n)=>(x%n+n)%n,dy=x=>x>0&&(x&(x-1))===0;
function solveSeven(r,stop=250,offset=0){
 const p=7,S=Array.from({length:21},(_,i)=>i),pows=[1,r,r*r%7];
 const mul=(a,b)=>mod(a%7+pows[Math.floor(a/7)]*(b%7),7)+7*mod(Math.floor(a/7)+Math.floor(b/7),3);
 const shift=(s,x)=>Math.floor(x/21)*21+mul(s,x%21);
 const E=[];for(let i=0;i<5;i++)E.push([i,5+i,-1]);for(let i=0;i<4;i++)E.push([i,i+1,-1],[5+i,6+i,i]);
 function net(v){const X=[0,0,0,0];for(let i=0;i<v.length;i++){
   const a=Math.floor(v[i]/21),b=Math.floor(v[(i+1)%v.length]/21);
   if(a>=5&&b>=5){X[Math.min(a,b)-5]+=a<b?1:-1;}
 }return X;}
 const col=(x,y)=>x.every((v,i)=>x.every((w,j)=>v*y[j]===w*y[i]));
 function search(g){
  const A=Array.from({length:210},()=>[]);
  for(const [u,v,k]of E)for(const s of S){const a=u*21+s,b=v*21+mul(s,k<0?0:g[k]);A[a].push(b);A[b].push(a);}
  const pool=[], n=A.length;
  const G=new Set();
  function extract(a,d,cap){
   const P=[],V=new Uint8Array(n);let n0=0,count=0;
   for(let b=0;b<10;b++){
    const root=b*21;
    function go(v,k){
     if(++n0>cap||count>=a)return;
     if(k===d){
      if(v===root&&P[1]<P.at(-1)){const Q=P.slice(),x=net(Q),f=x.find(x=>x!==0)??0;
       const B=(f<0?x.map(x=>-x):x).join(",");const key=d+"|"+B+"|"+P.map(y=>Math.floor(y/21)).sort((a,b)=>a-b).join(",");if(!G.has(key)){
        G.add(key);pool.push({W:Q,x});count++;}}
      return;
     }
     if(V[v]||Math.floor(v/21)<b)return;
     V[v]=1;P[k]=v;for(const u of A[v])go(u,k+1);V[v]=0;
    }
    go(root,0);if(n0>cap||count>=a)break;
   }
   return count;
  }
  function join(P,Q,d,shiftBy,budget){
   const X=P.W,Y=Q.W.map(x=>shift(shiftBy,x)),V=new Uint8Array(n),W=new Uint8Array(n);
   X.forEach(x=>V[x]=1);if(Y.some(x=>V[x]))return null;Y.forEach(x=>W[x]=1);
   const D=new Int16Array(n);D.fill(-1);const q=Y.slice();Y.forEach(y=>D[y]=0);
   for(let i=0;i<q.length;i++){const v=q[i];if(D[v]>=d)continue;for(const w of A[v])if(D[w]<0){D[w]=D[v]+1;if(!V[w])q.push(w);}}
   const hist=[],P0=new Uint8Array(n);let work=0;
   function go(v,k){
    if(++work>budget)return false;hist[k]=v;if(k===d)return !!W[v];
    P0[v]=1;
    for(const w of A[v])if(!P0[w]&&!V[w]&&(k+1===d?W[w]:!W[w]&&D[w]>=0&&D[w]+k+1<=d&&(D[w]+k+1-d)%2===0)){
      if(go(w,k+1)){P0[v]=0;return true;}}
    P0[v]=0;return false;
   }
   for(const r of X)if(D[r]>=0&&D[r]<=d&&(D[r]-d)%2===0&&go(r,0))return {first:X,second:Y,bridge:hist.slice(0,d+1)};
   return null;
  }
  let pCount=0;
  for(const d of [4,8,16,32]){
   if(d===32&&pool.length===0)extract(60,d,160000);else extract(d===32?18:d===16?35:45,d,d===32?90000:45000);
   const P=pool.slice(pCount);pCount=pool.length;
   const cases=[];
   for(const q of P)for(const p of pool)if(col(q.x,p.x)){
    const len=p.W.length+q.W.length;for(const target of [16,32,64,128,256]){const D=(target-2*len)/4;
     if(Number.isInteger(D)&&D>0&&D<=48)cases.push({p,q,D});}
   }
   cases.sort((a,b)=>a.D-b.D);
   for(const {p,q,D}of cases.slice(0,d===32?100:220))for(const s of S){
    const W=join(p,q,D,s,D<=16?3000:5500);if(W)return W;
   }
  }
  return null;
 }
 const R=[];let n=0;for(const a of S)for(const b of S)for(const c of S)for(const d of S){
  const g=[a,b,c,d];if(g.find(x=>x>=7)!==7||g.find(i=>i%7!==0)%7!==1)continue;
  n++;if(n<=offset)continue;if(n>offset+stop)return {r,n,R};
  const h=search(g);R.push({g,h});if(!h)notice([r,n,g]);
 }
 return {r,n,R};
}

function cold(r,g,h){
 const p=7,pow=[1,r,r*r%7],u=(x,y)=>((x%7+pow[Math.floor(x/7)]*(y%7))%7)+7*((Math.floor(x/7)+Math.floor(y/7))%3);
 const bound=210;
 function adjacent(x,y){
   if(x>y)return adjacent(y,x);
   const a=Math.floor(x/21),b=Math.floor(y/21),i=x%21,j=y%21;
   if(a<5&&b===a+5||a<5&&b===a+1&&b<5)return i===j;
   return a>=5&&b===a+1&&b<10&&u(i,g[a-5])===j;
 }
 function exp(C){
   const v=[0,0,0,0];
   C.forEach((x,i)=>{const a=Math.floor(x/21),b=Math.floor(C[(i+1)%C.length]/21);
     if(a>=5&&b>=5){v[Math.min(a,b)-5]+=a<b?1:-1;}
   });
   return v;
 }
 if(!h){
   assert([1,6].includes(g[3])&&g[0]===1&&g[1]===7&&g[2]===14);
   // The pair in slots 0 and 2 is an explicit nonadjacent translation/rotation pair.
   assert(g[0]!==0&&g[0]<7&&g[2]>=7&&u(g[0],g[2])!==u(g[2],g[0]));return 0;
 }
 const {cycle,first,second,bridge,shift}=h;
 assert(Array.isArray(first)&&Array.isArray(second)&&Array.isArray(bridge));
 for(const W of [first,second]){
   assert(dy(W.length)&&W.length>=4&&W.every((v,i)=>adjacent(v,W[(i+1)%W.length])));
 }
 assert(first.includes(bridge[0])&&second.includes(bridge.at(-1))&&bridge.length>=2);
 assert(bridge.slice(1).every((v,i)=>adjacent(v,bridge[i])));
 const all=[...first,...bridge.slice(1,-1),...second];
 assert(all.every(v=>Number.isInteger(v)&&v>=0&&v<bound));assert.equal(new Set(all).size,all.length);
 assert(dy(2*(first.length+second.length)+4*(bridge.length-1)));
 const a=exp(first),b=exp(second);
 assert(a.every((t,i)=>a.every((u,j)=>t*b[j]===u*b[i])));
 return all.length;
}
for(const r of [2,4]){
 const H=solveSeven(r,3000,0),args=new Set(),stats={};assert.equal(H.n,2280);assert.equal(H.R.length,2280);
 let local=0,total=0;
 for(const {g,h}of H.R){const k=g.join();assert(!args.has(k));args.add(k);const n=cold(r,g,h);if(!n)local++;else{
   total+=n;const q=[h.first.length,h.second.length,h.bridge.length-1].join(",");stats[q]=(stats[q]??0)+1;
 }}
 assert.equal(local,2);console.log(JSON.stringify({r,normalized:args.size,global:args.size-local,local,total,types:stats}));
}
