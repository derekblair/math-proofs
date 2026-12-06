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
function pumpWitnesses(k,l,p){
 const r=k+1,L=l+p;
 if(l<k)throw Error("literal model expects l>=k");
 const total=[];
 let oldCovers=0,oldSignatures=0,exe=0,missing=0,alt=0,expandCovers=0;
 for(let mask=0;mask<1<<r;mask++){
  const old=new Map;
  for(let ws=0;ws<1<<(3*l);ws++){
   let good=true;
   const C=Array.from({length:l},(_,j)=>ws>>(3*j)&7);
   for(let j=0;j<l;j++){
    const a=j?C[j-1]&1:mask&1;
    const x=j>=k?C[j-k]>>1&1:mask>>(j+1)&1;
    const z=C[j],s=z>>2&1;
    if(a+(z&1)+s!==2||x+(z>>1&1)+s!==2){good=false;break;}
   }
   if(!good)continue;
   const key=literalStrip(k,l,mask,C);
   if(!key)continue;
   oldCovers++;old.set(statekey(key),C);
  }
  oldSignatures+=old.size;
  if(!old.size)continue;
  const seed=statekey(start(k,mask,0)),layer=[new Map([[seed,null]])];
  for(let j=1;j<=L;j++){
   const B=new Map;
   for(const key of layer[j-1].keys())for(const M of next(unkey(key),k)){
    const b=statekey(M);
    if(!B.has(b))B.set(b,key);
   }
   layer.push(B);
   if(j===l){
    if(B.size!==old.size||[...B.keys()].some(key=>!old.has(key)))throw Error("DP and literal short covers disagree");
   }
  }
  const E=layer[L],need=new Set,loss=[];
  for(const a of old.keys()){
   if(E.has(a)){need.add(a);exe++;continue;}
   missing++;
   const M=unkey(a);
   const active=M.map((x,i)=>x>=0?i:-1).filter(x=>x>=0);
   const row=[...E.keys()].filter(z=>unkey(z).every((v,i)=>(v>=0)===(M[i]>=0)));
   const valid=[];
   for(const C of pm(active.concat(2*r,2*r+1),Array(2*r+2).fill(-1))){
    if(independentOutOK(M,C)){
     const cand=row.filter(key=>independentOutOK(unkey(key),C));
     if(!cand.length)throw Error('no expansion for exterior');
     valid.push(cand);alt++;
    }
   }
   // Greedily select an auditable small collection of explicit replacements.
   let left=valid;
   const used=[];
   while(left.length){
    let opt=null,max=-1;
    for(const key of row){
      const hits=left.filter(v=>v.includes(key)).length;
      if(hits>max){opt=key;max=hits;}
    }
    if(max<=0)throw Error("no witness");
    left=left.filter(v=>!v.includes(opt));used.push(opt);
    need.add(opt);
   }
   loss.push([Array.from(a,c=>c.charCodeAt(0)-1),valid.length,used.map(unkey)]);
  }
  const full=[];
  for(const key of need){
   let X=key,c=[];
   for(let j=L;j>0;j--){
    const pre=layer[j].get(X);
    const a=+(pre.charCodeAt(0)>0),b=+(X.charCodeAt(0)>0),d=+(X.charCodeAt(k)>0);
    c.push(b+2*d+4*(2-a-b));X=pre;
   }
   c.reverse();
   const got=literalStrip(k,L,mask,c);
   if(!got||statekey(got)!==key)throw Error("expansion has wrong literal pairing");
   full.push([unkey(key),c.join("")]);
   expandCovers++;
  }
  total.push([mask,full,loss]);
 }
 return {k,l,p,oldSignatures,oldCovers,exe,missing,alt,expandCovers,total};
}

function elevenControl(){
 const n=11,m=22,G=Array.from({length:m},()=>[]);
 const e=(x,y)=>{G[x].push(y);G[y].push(x);};
 for(let i=0;i<n;i++){e(2*i,2*((i+1)%n));e(2*i+1,2*((i+5)%n)+1);e(2*i,2*i+1);}
 const D=[];
 for(const f of [0,1]){
  const H=Array(m).fill(0);
  let nodes=0;
  function go(v,used,q){
    nodes++;
    if(q===m){H[v]++;return;}
    for(const u of G[v])if(!(used>>u&1))go(u,used|1<<u,q+1);
  }
  go(f,1<<f,1);
  D.push({f,nodes,H});
 }
 const misses=[];
 for(let q=0;q<=5;q++)for(const [a,b] of [[0,1],[0,0],[1,1]]){
  if(q===0&&a===b)continue;
  if(D[a].H[2*q+b]===0)misses.push([q,a,b]);
 }
 return {misses,nodes:D.map(x=>x.nodes)};
}
module.exports={solveBase,pumpWitnesses,elevenControl};
