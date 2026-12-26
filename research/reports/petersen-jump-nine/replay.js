// Standalone jump-nine certificate generator and literal replay. No npm dependencies.
// Run: node replay.js [optional-certificate.json]
// The base search and literal strip primitives come from the jump-five study:
// https://github.com/derekblair/math-proofs/commit/44c0f66c3e6e30bb0af2106232be5356b98a3f43
// Numeric strip words and all matching coverage are rechecked; random proposals confer no authority.
"use strict";
function statekey(M){return String.fromCharCode(...M.map(x=>x+1));}
function unkey(M){return Array.from(M,x=>x.charCodeAt(0)-1);}
function start(k,mask,extra){
 const r=k+1,M=Array(2*r+extra).fill(-1);
 for(let i=0;i<r;i++)if(mask>>i&1){M[i]=r+i;M[r+i]=i;}
 return M;
}
function next(M,k,endpointU=-1,endpointV=-1){
 const r=k+1,m=M.length;
 const w=m,u=m+1,z=m+2;
 const a=+(M[0]>=0),x=+(M[1]>=0);
 const out=[];
 for(let s=0;s<=1;s++){
  const b=2-a-s-+(endpointU>=0),y=2-x-s-+(endpointV>=0);
  if(b<0||b>1||y<0||y>1)continue;
  let T=M.slice();T.push(-1,-1,-1);
  function splice(L){
    if(L.length!==2)throw Error("bad degrees");
    const [[i,ci],[j,cj]]=L;
    if(ci&&cj&&T[i]===j)return false;
    const v=ci?T[i]:i,p=cj?T[j]:j;
    if(v<0||p<0||v===p)throw Error("invalid path components");
    if(ci)T[i]=-1;if(cj)T[j]=-1;
    T[v]=p;T[p]=v;return true;
  }
  let L=[];
  if(a)L.push([0,true]);if(b)L.push([w,false]);if(s)L.push([z,false]);
  if(endpointU>=0)L.push([endpointU,false]);
  if(!splice(L))continue;
  L=[];if(x)L.push([1,true]);if(y)L.push([u,false]);if(s)L.push([z,true]);
  if(endpointV>=0)L.push([endpointV,false]);
  if(!splice(L))continue;
  const place=i=>i===w?0:i===u?k:i>=2&&i<r?i-1:i>=r&&i<m?i:-1;
  const Q=Array(m).fill(-1);
  for(let i=0;i<T.length;i++)if(T[i]>=0){
    const f=place(i),g=place(T[i]);
    if(f<0||g<0)throw Error("nonfrontier port survives");
    Q[f]=g;
  }
  out.push(Q);
 }
 return out;
}
function gadget(k,s){
 const yes=[],no=[];let peak=0;
 for(let mask=1;mask<1<<(k+1);mask++){
  const seed=start(k,mask,0);
  const key=statekey(seed);
  let A=new Set([key]);
  for(let col=0;col<s;col++){
   let B=new Set;
   for(const a of A)for(const t of next(unkey(a),k)){
    const q=t.length;let legal=true;
    for(let j=k+1;j<q;j++)if(t[j]>=k+1){legal=false;break;}
    if(legal)B.add(statekey(t));
   }
   A=B;peak=Math.max(peak,A.size);
  }
  (A.has(key)?yes:no).push(mask);
 }
 return {k,s,yes,no,peak};
}

function solveBase(k,from,to,collect=false){
 const r=k+1;
 const s=2*r,t=s+1;
 const tasks=[];
 for(let n=from;n<=to;n++){
  for(let q=0;q<=Math.floor(n/2);q++){
   for(const [fu,fv] of [[0,1],[0,0],[1,1]]){
    if(q===0&&fu===fv)continue;
    if(n%2===0&&((q+fv-fu)&1)===0)continue;
    tasks.push({n,q,fu,fv});
   }
  }
 }
 function closuresOK(M,mask){
    for(let i=0;i<r;i++)if((M[i]>=0)!==!!(mask>>i&1))return false;
    let u=s,steps=0;
    const stubs=M.slice(0,s).filter(x=>x>=0).length;
    while(steps<=stubs){
     const x=M[u];
     if(x===t)return steps===stubs;
     if(x<0||x>=s)return false;
     u=x<r?x+r:x-r;steps+=2;
    }
    return false;
 }
 function outbits(m,v,markU=false){
   const a=+(m.charCodeAt(0)>0),b=+(v.charCodeAt(0)>0),y=+(v.charCodeAt(k)>0);
   const flag=2- +markU-a-b;
   if(flag<0||flag>1)throw Error("bad stored step");
   return b+2*y+4*flag;
 }
 function validate(T,mask,codes){
    const {n,q,fu,fv}=T;
    if(codes.length!==n)throw Error("bad walk bit length");
    const E=Array.from({length:2*n},()=>[]);
    const add=(a,b)=>{E[a].push(b);E[b].push(a);};
    for(let j=0;j<n;j++){
      const C=codes[j];
      if(C&1)add(2*j,2*((j+1)%n));
      if(C&2)add(2*j+1,2*((j+k)%n)+1);
      if(C&4)add(2*j,2*j+1);
    }
    const v1=fu,v2=2*q+fv;
    for(let j=0;j<E.length;j++)if(E[j].length!==(j===v1||j===v2?1:2))throw Error("wrong degree");
    const seen=new Set;
    let z=v1,p=-1;
    while(z!==undefined && !seen.has(z)){
      seen.add(z);
      if(z===v2)break;
      const a=E[z].find(v=>v!==p);p=z;z=a;
    }
    if(z!==v2||seen.size!==2*n)throw Error("not a literal Hamilton path");
    let mask2=0;
    if(codes[n-1]&1)mask2|=1;
    for(let i=1;i<r;i++)if(codes[n-k+i-1]&2)mask2|=1<<i;
    if(mask2!==mask)throw Error("wrap mismatch");
 }
 const masks=Array.from({length:1<<r},(_,i)=>i).sort((a,b)=>countBits(a)-countBits(b));
 function countBits(a){let k=0;for(;a;a&=a-1)k++;return k;}
 const result=[],passes=[];
 const transCache=new Map;
 function nextUntyped(M){
   if(transCache.has(M))return transCache.get(M);
   const V=next(unkey(M),k).map(statekey);
   transCache.set(M,V);return V;
 }
 let unresolved=tasks.slice(),peak=0;
 for(const mask of masks){
   if(!unresolved.length)break;
   const init=statekey(start(k,mask,2));
   const go=new Map,remaining=Array.from({length:to},()=>new Map);
   function transition(M,ku,kv){
     const id=ku+":"+kv+":"+M;
     if(!go.has(id))go.set(id,next(unkey(M),k,ku,kv).map(statekey));
     return go.get(id);
   }
   function finish(M,n){
     if(n===0)return closuresOK(unkey(M),mask);
     if(M.charCodeAt(s)===t+1)return false;
     const C=remaining[n];
     if(C.has(M))return C.get(M)!==null;
     for(const V of nextUntyped(M))if(finish(V,n-1)){C.set(M,V);return true;}
     C.set(M,null);return false;
   }
   const left=[[],[]];
   for(const fu of [0,1]){
     let end=0;
     for(const o of unresolved)if(o.q>end&&o.fu===fu)end=o.q;
     const U=left[fu];
     if(end>0){
       U[1]=new Map(transition(init,fu===0?s:-1,fu===1?s:-1).map(x=>[x,init]));
       for(let q=2;q<=end;q++){
         const a=new Map;
         for(const A of U[q-1].keys())for(const P of nextUntyped(A))if(!a.has(P)&&P.charCodeAt(s)!==t+1)a.set(P,A);
         U[q]=a;peak=Math.max(peak,a.size);
       }
     }
   }
   const rest=[];let count=0;
   for(const T of unresolved){
     const {n,q,fu,fv}=T;
     const ku=q===0?(fu===0?s:t):(fv===0?t:-1);
     const kv=q===0?(fu===1?s:t):(fv===1?t:-1);
     const cand=q===0?[init]:left[fu][q].keys();
     let win=null,pre=null;
     for(const A of cand){
       for(const M of transition(A,ku,kv)){
         if(finish(M,n-q-1)){win=M;pre=A;break;}
       }
       if(win)break;
     }
     if(!win){rest.push(T);continue;}
     const codes=[];
     let k1=pre;
     for(let j=q;j>0;j--){
       const prev=left[fu][j].get(k1);codes.push(outbits(prev,k1,j===1&&fu===0));k1=prev;
     }
     codes.reverse();
     codes.push(outbits(pre,win,ku>=0));let L=win;
     for(let j=n-q-1;j>0;j--){const V=remaining[j].get(L);codes.push(outbits(L,V));L=V;}
     validate(T,mask,codes);
     if(collect)result.push([n,q,fu,fv,String.fromCharCode(...codes.map(x=>48+x))]);
     count++;
   }
   if(count)passes.push([mask,count]);
   unresolved=rest;
 }
 return {k,from,to,tasks:tasks.length,unresolved,passes,peak,transitionCache:transCache.size,result};
}

function pathOK(M,E){
 const s=M.length,t=s+1,w=M.filter(x=>x>=0).length;
 let v=s,c=0;
 for(let z=0;z<=w;z++){
  v=E[v];
  if(v===t)return c===w;
  c+=2;v=M[v];
  if(v<0)return false;
 }
 return false;
}
function* pm(X,E){
 if(X.length===0){yield E.slice();return;}
 const a=X[0];
 for(let d=1;d<X.length;d++){
  const b=X[d];E[a]=b;E[b]=a;
  yield* pm(X.slice(1,d).concat(X.slice(d+1)),E);
  E[a]=E[b]=-1;
 }
}


function literalStrip(k,l,mask,codes){
 const r=k+1,n=2*l,ext=2*r,E=Array.from({length:n+ext},()=>[]);
 const add=(a,b)=>{E[a].push(b);E[b].push(a);};
 for(let i=0;i<r;i++)if(mask>>i&1)add(n+r+i,i===0?0:2*(i-1)+1);
 for(let j=0;j<l;j++){
  const b=codes[j];
  if(b&1)add(2*j,j+1<l?2*(j+1):n);
  if(b&2)add(2*j+1,j+k<l?2*(j+k)+1:n+1+j+k-l);
  if(b&4)add(2*j,2*j+1);
 }
 for(let i=0;i<n;i++)if(E[i].length!==2)return null;
 const M=Array(ext).fill(-1),seen=new Set;
 for(let u=n;u<n+ext;u++){
  if(seen.has(u)||!E[u].length)continue;
  if(E[u].length!==1)throw Error("branch at boundary");
  let v=u,p=-1;
  while(v!==undefined){
   if(seen.has(v))throw Error("cycle with boundary");
   seen.add(v);
   if(v>=n&&v!==u)break;
   const w=E[v].find(z=>z!==p);p=v;v=w;
  }
  if(v===undefined||v<n||u===v)throw Error("broken path");
  M[u-n]=v-n;M[v-n]=u-n;
 }
 if(seen.size!==n+M.filter(x=>x>=0).length)return null;
 return M;
}
function independentOutOK(M,E){
 const ends=[M.length,M.length+1],b=M.length;
 const need=M.filter(x=>x>=0).length+2;
 const seen=new Set([ends[0]]),todo=[ends[0]];
 for(let i=0;i<todo.length;i++){
  const v=todo[i];
  for(const x of [E[v],v<b?M[v]:-1])if(x>=0&&!seen.has(x)){seen.add(x);todo.push(x);}
 }
 return seen.has(ends[1])&&seen.size===need;
}

const matchBasis=new Map([[2,[[1,0]]]]);
function getBasis(t){
 if(matchBasis.has(t))return matchBasis.get(t);
 const prev=getBasis(t-2), out=[];
 for(const a of prev){
   const x=a[t-3];
   const swap=a.concat(x,t-3);swap[x]=t-2;swap[t-3]=t-1;
   out.push(swap,a.concat(t-1,t-2));
 }
 matchBasis.set(t,out);return out;
}
function makesCycle(a,b){
 let v=0;
 for(let j=0;j<a.length/2;j++){
   v=b[a[v]];
   if(v===0)return 2*j+2===a.length;
 }
 return false;
}
function project(a){
 let bits=0n;
 for(const b of getBasis(a.length))bits=(bits<<1n)|BigInt(makesCycle(a,b));
 return bits;
}
function restrictMatching(M,active){
 const ix=new Map(active.map((u,i)=>[u,i]));
 return active.map(u=>ix.get(M[u]));
}
function spanningSubset(old,rows){
 const basis=new Map(), t=getBasis(old.length).length;
 function reduce(x){
   let combination=0n;
   for(let i=t-1;i>=0;i--)if((x>>BigInt(i))&1n){
      if(!basis.has(i))return {x,i,combination};
      const entry=basis.get(i);x^=entry[0];combination^=entry[1];
   }
   return {x,combination};
 }
 for(let j=0;j<rows.length;j++){
   const v=reduce(project(rows[j]));
   if(v.x)basis.set(v.i,[v.x,v.combination^(1n<<BigInt(j))]);
 }
 const z=reduce(project(old));
 if(z.x)return null;
 return rows.map((_,i)=>i).filter(i=>(z.combination>>BigInt(i))&1n);
}


function auditPaths(data,jump,first,last){
 const seen=new Set();
 for(const [n,q,a,b,word] of data.result){
   if(n<first||n>last)continue;
   const s=a,t=2*q+b;
   const edges=Array.from({length:2*n},()=>[]);
   function add(v,w){edges[v].push(w);edges[w].push(v);}
   if(word.length!==n||!/^[0-7]+$/.test(word)) throw Error("invalid base word");
   for(let i=0;i<n;i++){
     const bits=+word[i];
     if(bits&1)add(2*i,2*((i+1)%n));
     if(bits&2)add(2*i+1,2*((i+jump)%n)+1);
     if(bits&4)add(2*i,2*i+1);
   }
   const key=[n,q,a,b].join(",");
   if(s===t||seen.has(key))throw Error("bad key");
   seen.add(key);
   if(!edges.every((E,v)=>E.length===(v===s||v===t?1:2)))throw Error("bad degree");
   const found=new Set([s]),stack=[s];
   while(stack.length)for(const v of edges[stack.pop()])if(!found.has(v)){found.add(v);stack.push(v);}
   if(found.size!==2*n)throw Error("not connected");
 }
 let expected=0;
 for(let n=first;n<=last;n++)for(let q=0;2*q<=n;q++)for(const [a,b] of [[0,0],[0,1],[1,1]]){
   if(q===0&&a===b)continue;
   if(jump%2&&n%2===0&&(q+a+b)%2===0)continue;
   expected++;
   if(!seen.has([n,q,a,b].join(",")))throw Error("unwitnessed orbit");
 }
 if(expected!==seen.size)throw Error("unexpected orbit");
 return expected;
}


// Generates exactly the realizable local signatures for a block whose length is the jump.
// Matching indices use the existing transfer format, with right ports before left ports.
function generateShortCatalogue(k){
 const r=k+1, out=[];
 for(const first of [0,1]){
  function walk(i,outer,left,right,word,mate,loose){
   if(i===k){
    if(outer){
     if(loose===null)throw Error("unmatched opening");
     mate[0]=loose;mate[loose]=0;
    }
    out.push({left,right:right|outer,word,M:mate.slice()});
    if(outer){mate[0]=-1;mate[loose]=-1;}
    return;
   }
   const a=r+i+1,b=i+1;
   if(outer){
    mate[a]=b;mate[b]=a;
    walk(i+1,1,left|(1<<(i+1)),right|(1<<(i+1)),word+"3",mate,loose);
    mate[a]=mate[b]=-1;
   }
   for(const incoming of [0,1]){
     const port=incoming?a:b;
     if(outer){
      mate[loose]=port;mate[port]=loose;
      walk(i+1,0,left|(incoming<<(i+1)),right|((1-incoming)<<(i+1)),word+(4+2*(1-incoming)),mate,null);
      mate[loose]=mate[port]=-1;
     } else {
      walk(i+1,1,left|(incoming<<(i+1)),right|((1-incoming)<<(i+1)),word+(5+2*(1-incoming)),mate,port);
     }
   }
  }
  walk(0,first,first,0,"",Array(2*r).fill(-1),first?r:null);
 }
 return out;
}


function compose8(A,B,r){
 const Q=Array(2*r).fill(-1);
 let middle=0, expected=0;
 for(let i=0;i<r;i++){
  if((A[i]>=0)!==(B[r+i]>=0))throw Error("different joining mask");
  if(B[r+i]>=0)expected|=1<<i;
 }
 for(let u=0;u<2*r;u++){
  if(Q[u]>=0)continue;
  let v=(u<r?B:A)[u], useB=u<r;
  if(v<0)continue;
  while(useB?v>=r:v<r){
   const i=useB?v-r:v,bit=1<<i;
   if(middle&bit)throw Error("double traversal in walking from exterior");
   middle|=bit;
   v=useB?A[i]:B[r+i];useB=!useB;
  }
  if((u===v)||Q[v]>=0)throw Error("invalid composition");
  Q[u]=v;Q[v]=u;
 }
 return middle===expected?Q:null;
}

function closedCover(group,arr){
 const active=group.active,old=restrictMatching(group.cases[0].M,active);
 const candidates=arr.map(x=>restrictMatching(x.M,active));
 const pairs=old.map((v,i)=>[i,v]).filter(([u,v])=>u<v);
 const [start,first]=pairs[0], E=Array(old.length).fill(-1), chosen=[];
 let missed=null,checks=0;
 function go(last,used){
  if(used===(1<<pairs.length)-1){
   E[start]=last;E[last]=start;
   checks++;
   if(!chosen.some(i=>makesCycle(candidates[i],E))){
    const j=candidates.findIndex(q=>makesCycle(q,E));
    if(j<0){missed=E.slice();return;}
    chosen.push(j);
   }
   return;
  }
  for(let i=1;i<pairs.length&&!missed;i++)if(!(used>>i&1))for(const a of [0,1]){
   const first=pairs[i][a],end=pairs[i][1-a];
   E[last]=first;E[first]=last;go(end,used|1<<i);
   if(missed)break;
  }
 }
 go(first,1);
 return {ok:missed===null,checks,chosen,missed};
}

// Depends on transfer.js and the matching basis, catalogue and block composition helpers in prior Petersen audits.

function advance(m,letter,k){return (letter&1)|((m>>1)&~1)|((letter>>1&1)<<k);}
function createBlockSampler(k,catalog,L){
 const W=1<<(k+1),arcs=Array.from({length:W},()=>[]);
 for(const g of catalog)arcs[g.left].push(g);
 const suffix=new Map;
 let z=183725134;
 const rand=()=>{z^=z<<13;z^=z>>>17;z^=z<<5;return (z>>>0)/4294967296;};
 function counts(right){
  if(suffix.has(right))return suffix.get(right);
  const D=[new Float64Array(W)];D[0][right]=1;
  for(let j=1;j<=L;j++){
   const row=new Float64Array(W),prev=D[j-1];
   for(let m=0;m<W;m++)for(const a of arcs[m])row[m]+=prev[a.right];
   D.push(row);
  }
  suffix.set(right,D);return D;
 }
 function draw(left,right,blocks){
  const D=counts(right);
  if(!D[blocks][left])return null;
  let M=start(k,left,0),m=left,word="";
  for(let j=blocks;j>0;j--){
   const previous=D[j-1],edges=arcs[m];
   let u=rand()*D[j][m],sel;
   for(const a of edges){u-=previous[a.right];if(u<0){sel=a;break;}}
   if(!sel)throw Error("no sampled arc");
   M=compose8(M,sel.M,k+1);if(!M)return null;
   m=sel.right;word+=sel.word;
  }
  return {M,word};
 }
 return {draw,counts};
}
function identityCatalogue(k,catalog,blocks,cap,draw){
 const W=1<<(k+1),result=new Map;
 let tries=0;
 for(let m=1;m<W;m++){
  const original=statekey(start(k,m,0));
  for(let j=0;j<cap;j++){
    tries++;
    const x=draw(m,m,blocks);
    if(x&&statekey(x.M)===original){result.set(m,x.word);break;}
  }
 }
 let full=0;
 for(const g of catalog){
  let m=g.left;
  for(let i=0;i<=k;i++){
   if(result.has(m)){
    const w=g.word.slice(0,i)+result.get(m)+g.word.slice(i);
    const M=literalStrip(k,w.length,g.left,w.split("").map(Number));
    if(!M||statekey(M)!==statekey(g.M))throw Error("identity splice");
    g.direct=w;full++;break;
   }
   m=advance(m,Number(g.word[i]),k);
  }
 }
 return {full,masks:result.size,tries};
}
function findLong(k,old,active,draw,left,right,blocks,cap){
 const key=statekey(old), found=new Map, compressed=restrictMatching(old,active);
 const t=getBasis(active.length).length, pivots=Array(t).fill(null), target=project(compressed);
 let tries=0;
 function reduce(x){
  let c=0n;
  for(let i=t-1;i>=0;i--)if((x>>BigInt(i))&1n){
   if(!pivots[i])return {x,i,c};
   x^=pivots[i][0];c^=pivots[i][1];
  }
  return {x,c};
 }
 const reps=[];
 for(let i=0;i<cap;i++){
  tries++;
  const x=draw(left,right,blocks);if(!x)continue;
  const q=statekey(x.M);
  if(q===key)return {how:"direct",words:[x],tries};
  if(found.has(q))continue;found.set(q,x);
  const a=reduce(project(restrictMatching(x.M,active)));
  if(!a.x)continue;
  pivots[a.i]=[a.x,a.c^(1n<<BigInt(reps.length))];reps.push(x);
  const u=reduce(target);
  if(!u.x)return {how:"rank",words:reps.filter((_,j)=>(u.c>>BigInt(j))&1n),tries};
 }
 return {how:"missing",words:[...found.values()],tries};
}

// Mirror constructions and replay selected words and projected XOR certificates.

function oppositeMask(m,k){
 let a=m&1;for(let i=1;i<=k;i++)if((m>>i)&1)a|=1<<(k+1-i);return a;
}
function mirrorWord(w,left,k){
 const L=w.length, out=Array(L).fill(0);
 for(let i=0;i<L;i++){
  const code=+w[i];
  if(code&4)out[L-1-i]|=4;
  if((code&1)&&i+1<L)out[L-2-i]|=1;
  if((code&2)&&i+k<L)out[L-1-i-k]|=2;
 }
 if(left&1)out[L-1]|=1;
 for(let i=1;i<=k;i++)if((left>>i)&1)out[L-i]|=2;
 return out;
}
function verifyLong(k,g){
 if(g.words.some(x=>x.word.length!==99))throw Error('bad mirror/initial width');
 const active=g.M.map((v,i)=>v>=0?i:-1).filter(i=>i>=0);
 const old=project(restrictMatching(g.M,active));
 let c=0n;
 for(const {M,word} of g.words){
  const now=literalStrip(k,word.length,g.left,word.split("").map(Number));
  if(!now||statekey(M)!==statekey(now)||M.some((v,i)=>(v>=0)!==(g.M[i]>=0)))throw Error("bad literal replay");
  c^=project(restrictMatching(M,active));
 }
 if(c!==old)throw Error("bad final row projection");
}
function reflectAndVerify(data,k){
 const W=1<<(k+1), key=(a,b)=>a*W+b;
 const ix=new Map(data.final.map(g=>[key(g.left,g.right),g])),todo=[];
 let reflect=0,coverWords=0; const mirrors=[];
 for(const g of data.final){verifyLong(k,g);coverWords+=g.words.length;}
 for(const g of data.missing){
  const src=ix.get(key(oppositeMask(g.right,k),oppositeMask(g.left,k)));
  if(!src){const {available,...small}=g;todo.push(small);continue;}
  const w=mirrorWord(src.word,src.left,k),M=literalStrip(k,k,g.left,w);
  if(!M||statekey(M)!==statekey(g.M))throw Error("wrong short reflection");
  const words=src.words.map(v=>{
   const w=mirrorWord(v.word,src.left,k),M=literalStrip(k,w.length,g.left,w);
   if(!M)throw Error("bad mirrored word");
   return {M,word:w.join("")};
  });
  verifyLong(k,{...g,words});
  mirrors.push({left:g.left,right:g.right,how:'reflected',words}); coverWords+=words.length;reflect++;
 }
 return {todo,reflect,coverWords,mirrors};
}

// Depends on transfer.js and the matching basis, catalogue and block composition helpers in prior Petersen audits.

const sharedProjections=new Map;
function representativeTable(nports){
 const projectionMemo=sharedProjections;
 function keyFor(a){return String.fromCharCode(...a);}
 function prune(states){
  if(states.size<4)return states;
  const buckets=new Map;
  for(const [key,[M,w]] of states){
   const a=M.map((x,i)=>x>=0?i:-1).filter(i=>i>=0);
   let mask=0;for(const i of a)mask|=1<<i;
   if(!buckets.has(mask))buckets.set(mask,{active:a,items:[]});
   buckets.get(mask).items.push([key,[M,w]]);
  }
  const kept=new Map;
  for(const {active,items} of buckets.values()){
   const m=active.length;
   if(m<2||items.length<=(1<<(m/2-1))){
    for(const [k,x] of items)kept.set(k,x);
    continue;
   }
   const P=new Map;
   for(const [key,[M,w]] of items){
    const compact=restrictMatching(M,active), u=keyFor(compact);
    let q=projectionMemo.get(u);
    if(q===undefined){q=project(compact);if(projectionMemo.size>=240000)projectionMemo.clear();projectionMemo.set(u,q);}
    while(q){
     const i=q.toString(2).length-1;
     if(P.has(i)){q^=P.get(i);continue;}
     P.set(i,q);kept.set(key,[M,w]);break;
    }
   }
  }
  return kept;
 }
 return prune;
}
function rankChunks(k,blocks,groups,left,desired){
 const r=k+1,W=1<<r,arcs=groups;
 const prune=representativeTable(2*r);
 const R=[new Uint8Array(W)];for(const g of desired)R[0][g.right]=1;
 for(let d=1;d<=blocks;d++){
   const next=new Uint8Array(W);
   for(let a=0;a<W;a++)if(arcs[a].some(g=>R[d-1][g.right]))next[a]=1;
   R.push(next);
 }
 const root=start(k,left,0);
 let A=new Map([[left,new Map([[statekey(root),[root,""]]])]]),peak=1,rawPeak=1;
 for(let d=blocks;d>0;d--){
  const B=new Map;
  for(const [mask,rows] of A)for(const g of arcs[mask]){
   if(!R[d-1][g.right])continue;
   if(!B.has(g.right))B.set(g.right,new Map);
   const dest=B.get(g.right);
   for(const [M,w] of rows.values()){
    const newM=compose8(M,g.M,r);if(!newM)continue;
    const x=statekey(newM);
    if(!dest.has(x))dest.set(x,[newM,w+g.word]);
   }
  }
  rawPeak=Math.max(rawPeak,[...B.values()].reduce((n,x)=>n+x.size,0));
  for(const [a,rows] of B)B.set(a,prune(rows));
  peak=Math.max(peak,[...B.values()].reduce((n,x)=>n+x.size,0));
  A=B;
 }
 return {A,peak,rawPeak};
}

// Resolves remaining supports using exact intermediate row-span compression.
function finishRank(k,blocks,leftMin,leftMax,unresolved){
 const W=1<<(k+1),arcs=Array.from({length:W},()=>[]),byLeft=Array.from({length:W},()=>[]);
 for(const g of generateShortCatalogue(k))arcs[g.left].push(g);
 for(const g of unresolved)byLeft[g.left].push(g);
 const stats={direct:0,rank:0,closed:0,miss:0,rawPeak:0,peak:0,coverWords:0}, result=[],fail=[];
 for(let l=leftMin;l<leftMax;l++){
  const wanted=byLeft[l];if(!wanted.length)continue;
  const r=rankChunks(k,blocks,arcs,l,wanted);
  stats.peak=Math.max(stats.peak,r.peak);stats.rawPeak=Math.max(stats.rawPeak,r.rawPeak);
  for(const g of wanted){
   const candidates=r.A.get(g.right)??new Map;
   const active=g.active,short=statekey(g.M);
   const data=[...candidates.values()].map(([M,word])=>({M,word}));
   let selected,how;
   if(g.left===W-1&&g.right===W-1){
    const word="3".repeat(k*blocks),M=literalStrip(k,k*blocks,l,word.split("").map(Number));
    if(!M||statekey(M)!==short)throw Error("full-mask direct word");
    selected=[{word,M}];how="direct";
   } else if(candidates.has(short)){
    const [M,word]=candidates.get(short);selected=[{word,M}];how="direct";
   } else if(data.length){
    const ids=spanningSubset(restrictMatching(g.M,active),data.map(x=>restrictMatching(x.M,active)));
    if(ids){how="rank";selected=ids.map(i=>data[i]);}
    else {
     const d=closedCover({...g,cases:[g]},data);
     if(d.ok){how="closed";selected=d.chosen.map(i=>data[i]);}
     else {stats.miss++;fail.push({left:l,right:g.right,active,old:g.M,exterior:d.missed,words:data.length});continue;}
    }
   } else {stats.miss++;fail.push({left:l,right:g.right,active,old:g.M,words:0});continue;}
   stats[how]++;stats.coverWords+=selected.length;
   for(const x of selected){
    const M=literalStrip(k,k*blocks,l,x.word.split("").map(Number));
    if(!M||statekey(M)!==statekey(x.M)||M.some((v,i)=>(v>=0)!==(g.M[i]>=0)))throw Error("invalid long literal");
   }
   if(how==="rank"){
    const t=project(restrictMatching(g.M,active));
    const sum=selected.reduce((v,x)=>v^project(restrictMatching(x.M,active)),0n);
    if(sum!==t)throw Error("bad rank identity");
   }
   result.push({left:l,right:g.right,how,words:selected});
  }
 }
 return {stats,result,fail};
}


  const k=9,blocks=11,cap=1536;
  const base=solveBase(k,19,198,true);
  const paths=auditPaths(base,k,19,198);
  const old=generateShortCatalogue(k);
  if(old.length!==9353)throw Error("incomplete short catalogue");
  const signatures=new Set;
  for(const g of old){
    const M=literalStrip(k,k,g.left,g.word.split("").map(Number));
    const key=g.left+":"+g.right+":"+statekey(g.M);
    if(g.word.length!==k||!M||statekey(M)!==statekey(g.M)||signatures.has(key))
      throw Error("invalid or repeated short signature");
    signatures.add(key);
  }
  const machine=createBlockSampler(k,old,blocks);
  const identity=identityCatalogue(k,old,blocks-1,384,machine.draw);
  const final=[],missing=[];
  for(const g of old){
   const active=g.M.map((v,i)=>v>=0?i:-1).filter(i=>i>=0);
   const x=g.direct?{how:"direct",words:[{M:g.M,word:g.direct}]}:
      findLong(k,g.M,active,machine.draw,g.left,g.right,blocks,cap);
   if(x.how==="missing"){missing.push({...g,active,available:[]});continue;}
   final.push({...g,active,how:x.how,words:x.words});
  }
  const {todo,reflect,coverWords,mirrors}=reflectAndVerify({final,missing},k);
  const remaining=[],summary=[],fail=[];
  for(let i=0;i<1024;i+=32){
   const a=finishRank(k,blocks,i,i+32,todo);
   summary.push(a.stats);remaining.push(...a.result);fail.push(...a.fail);
  }
  const verified=final.length+mirrors.length+remaining.length;
  if (paths !== 22005 || verified !== 9353 || fail.length || verified !== old.length)
    throw Error("incomplete replay: " + JSON.stringify({paths, verified, missing:fail}));
  const direct = final.filter(g=>g.how==="direct").length;
  const rank = final.filter(g=>g.how==="rank").length;
  const sum = (key) => summary.reduce((n,x)=>n+x[key],0);
  if(direct!==3812 || rank!==4649 || mirrors.length!==187 ||
     sum("direct")!==7 || sum("rank")!==698 || sum("closed")!==0 ||
     coverWords+sum("coverWords")!==96147) throw Error("unexpected certificate totals");
  console.log(JSON.stringify({basePaths:paths,shortSignatures:verified,
   longWords:coverWords+sum("coverWords"),direct,rank,reflected:mirrors.length,
   fallbackDirect:sum("direct"),fallbackRank:sum("rank"),
   maxCandidates:Math.max(...summary.map(x=>x.rawPeak)),
   maxRepresentatives:Math.max(...summary.map(x=>x.peak))},null,2));
  if(process.argv[2]) require("node:fs").writeFileSync(process.argv[2],
    JSON.stringify({base,old,final,mirrors,remaining})+"\n");

