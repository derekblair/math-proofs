"use strict";
// Matrices are flat, symmetric, irreflexive tables. -1 denotes disconnected/
// unsaturated, and every other integer is an index in this frame's weak order.
const bot=-1, blank=k=>Array(k*k).fill(bot);
function levels(F){return [...new Set(F.flat().filter(v=>v>=0))].sort((a,b)=>a-b);}
function norm(...F){const r=new Map(levels(F).map((v,i)=>[v,i]));return F.map(a=>a.map(v=>v<0?bot:r.get(v)));}
const key=F=>F.map(a=>a.join(",")).join(";");
function close(I,k){
  I=I.slice();
  for(let h=0;h<k;h++)for(let u=0;u<k;u++)if(u!==h)
    for(let v=u+1;v<k;v++)if(v!==h)
      I[u*k+v]=I[v*k+u]=Math.max(I[u*k+v],Math.min(I[u*k+h],I[h*k+v]));
  return I;
}
function combine(A,B,k){return close(A.map((v,j)=>Math.max(v,B[j])),k);}
function addEdge(O,r,u,v){
  const k=r.length;
  if(r[u]<0||r[v]<0)return O;
  const Z=O.slice();Z[u*k+v]=Z[v*k+u]=Math.max(O[u*k+v],Math.min(r[u],r[v]));
  return close(Z,k);
}
function projection(B,C,F){
  const ids=C.map(v=>B.indexOf(v)),k=B.length;
  return F.length===1?[ids.map(i=>i<0?bot:F[0][i])]:
    [ids.map(i=>i<0?bot:F[0][i]),...F.slice(1).map(A=>ids.flatMap(i=>ids.map(j=>i<0||j<0?bot:A[i*k+j])))];
}
function maskProj(M,B,C){
  let Z=0n;
  for(let j=0;j<C.length;j++){const i=B.indexOf(C[j]);if(i>=0&&(M>>BigInt(i)&1n))Z|=1n<<BigInt(j);}
  return Z;
}
function newLevel(F,which){return F.map(A=>A.map(x=>x>=which?x+1:x));}
function replace(F,lookup){return F.map(A=>A.map(x=>x<0?bot:lookup[x]));}
// All weak-order amalgamations of two compact frames. 'known' lists the
// original A-frame tokens realizing the child-query observations; the child
// record uses its own normalized joint ordering of query + inside observations.
function* lift(A,known,child){
  const C=[child.r,child.o,child.i], na=levels(A).length, nb=levels(C).length;
  const bindA=Array(na).fill(-1),bindB=Array(nb).fill(-1);
  for(let f=0;f<known.length;f++)for(let j=0;j<known[f].length;j++){
    const a=known[f][j], b=C[f][j];
    if(a<0||b<0){if(a!==b)return;continue;}
    if((bindA[a]>=0&&bindA[a]!==b)||(bindB[b]>=0&&bindB[b]!==a))return;
    bindA[a]=b;bindB[b]=a;
  }
  const ma=[],mb=[];
  function* dfs(a,b,l){
    if(a===na&&b===nb){yield [replace(A,ma),replace(C,mb)];return;}
    if(a<na&&bindA[a]<0){ma[a]=l;yield* dfs(a+1,b,l+1);}
    if(b<nb&&bindB[b]<0){mb[b]=l;yield* dfs(a,b+1,l+1);}
    if(a<na&&b<nb&&(bindA[a]<0||bindA[a]===b)&&(bindB[b]<0||bindB[b]===a)){
      ma[a]=mb[b]=l;yield* dfs(a+1,b+1,l+1);
    }
  }
  yield* dfs(0,0,0);
}
// Enumerate every inside table relative to a given (r,o) frame, using
// weighted forests and insertion/tie of edge levels, never absolute ranks.
function* bases(r,o,possible=null,edgeLimit=null){
  const k=r.length, edges=[];
  for(let u=0;u<k;u++)if(r[u]>=0)for(let v=u+1;v<k;v++)if(r[v]>=0&&(!possible||possible[u*k+v]>=0))edges.push([u,v]);
  const dedup=new Set;
  function* g(start,P,F,nEdges){
    const [r,o,I]=F,C=close(I,k), K=key([r,o,C]);
    if(!dedup.has(K)){dedup.add(K);yield [r,o,C];}
    if(edgeLimit!==null&&nEdges===edgeLimit)return;
    for(let slot=start;slot<edges.length;slot++){
      const [u,v]=edges[slot],pu=P[u],pv=P[v];
      if(pu===pv)continue;
      const Q=P.map(x=>x===pu?pv:x), hi=Math.min(r[u],r[v]);
      for(let d=0;d<=hi;d++){
        let T=I.slice();T[u*k+v]=T[v*k+u]=d;yield* g(slot+1,Q,[r,o,T],nEdges+1);
        let [rr,oo,TT]=newLevel(F,d);TT[u*k+v]=TT[v*k+u]=d;yield* g(slot+1,Q,[rr,oo,TT],nEdges+1);
      }
    }
  }
  yield* g(0,r.map((_,i)=>i),[r,o,blank(k)],0);
}
function counter(T,E,mode="spectrum",required=new Set,forbidden=new Set){
  if(!["spectrum","total","maximum"].includes(mode))throw Error("mode");
  const memo=new Map, forestMemo=new Map, stats={calls:0,merges:0,joins:0,records:0};
  const structure=new Map;
  // Static outside-independent upper bound on inside connectivity. This
  // only prunes impossible forest shapes and adds no rank information.
  function pre(x) {
    const B=x.B,k=B.length,Z=B.map(()=>0);
    let n=0, A=blank(k);
    for(const y of [x.a,x.b])if(y){
      const [m,J]=pre(y);n+=m;
      const [,K]=projection(y.B,B,[y.B.map(()=>0),J]);A=combine(A,K,k);
    }
    if(x.k==="e"){const [u,v]=E[x.e].map(j=>B.indexOf(j));A=addEdge(A,Z,u,v);n++;}
    structure.set(x,[n,A]);return [n,A];
  }
  pre(T);
  function getBases(r,o,x){
    const [n,P]=structure.get(x),cap=Math.min(n,r.length);
    const K=cap+";"+key([r,o,P]);
    if(!forestMemo.has(K))forestMemo.set(K,[...bases(r,o,P,cap)]);
    return forestMemo.get(K);
  }
  function solve(x,R,O){
    const [r,o]=norm(R,O), K=key([r,o]),B=x.B,k=B.length;
    if(!memo.has(x))memo.set(x,new Map);
    const memoX=memo.get(x);if(memoX.has(K))return memoX.get(K);
    stats.calls++;
    const S=new Map;
    function put(M,F,W,ell,selected=0,h=0){
      const [r,o,i]=norm(...F), z=key(norm(r,o));
      if(z!==K)throw Error("context ancestry");
      const J=M+"|"+key([r,o,i]), oldRow=S.get(J), dd=ell-levels([r,o,i]).length;
      h+=selected;
      if(mode==="maximum"&&oldRow&&oldRow.h>h)return;
      const old=mode==="maximum"&&oldRow&&oldRow.h<h?[]:oldRow?.w??[];
      const shift=mode==="spectrum"?selected:0;
      if(dd<0)throw Error("rank level lost before transition accounting");
      const s=(dd+selected)%2?-1n:1n;
      const poly=Array(Math.max(old.length,W.length+shift)).fill(0n);
      for(let j=0;j<old.length;j++)poly[j]=old[j];
      for(let j=0;j<W.length;j++)poly[j+shift]+=s*W[j];
      if(mode!=="maximum"&&poly.every(v=>!v))S.delete(J);
      else S.set(J,{M,r,o,i,w:poly,h});
    }
    if(structure.get(x)[0]===0)put(0n,[r,o,blank(k)],[1n],levels([r,o]).length);
    else if(x.k==="iv"){
      const a=x.a,C=a.B, known=projection(B,C,[r,o]);
      for(const z of solve(a,...known).values())for(const [F,G] of lift([r,o],known,z)){
        stats.merges++;
        const [,I]=projection(C,B,[G[0],G[2]]);put(maskProj(z.M,C,B),[...F,I],z.w,levels([...F,...G]).length,0,z.h);
      }
    }else if(x.k==="fv"){
      const a=x.a,C=a.B,v=C.find(v=>!B.includes(v)),j=C.indexOf(v);
      for(let d=-1;d<=levels([r,o]).length;d++)for(const ins of d===-1||d===levels([r,o]).length?[true]:[false,true]){
        const F=ins&&d>=0?newLevel([r,o],d):[r,o], U=projection(B,C,F);
        U[0][j]=d;
        for(const z of solve(a,...U).values())if(Boolean(z.M>>BigInt(j)&1n)===(d>=0)){
          put(maskProj(z.M,C,B),projection(C,B,[z.r,z.o,z.i]),z.w,levels([z.r,z.o,z.i]).length,0,z.h);
        }
      }
    }else if(x.k==="e"){
      const [u,v]=E[x.e].map(j=>B.indexOf(j)),m=(1n<<BigInt(u))|(1n<<BigInt(v));
      const known=[r,addEdge(o,r,u,v)];
      for(const z of solve(x.a,...known).values())for(const [F,G] of lift([r,o],known,z)){
        stats.merges++;
        const [r,o]=F,I=G[2], J=addEdge(I,r,u,v);
        if(!required.has(x.e))put(z.M,[r,o,J],z.w,levels([...F,...G]).length,0,z.h);
        if(!forbidden.has(x.e)&&r[u]>=0&&r[u]===r[v]&&!(m&z.M)&&combine(I,o,k)[u*k+v]<r[u])
          put(z.M|m,[r,o,J],z.w,levels([...F,...G]).length,1,z.h);
      }
    }else if(x.k==="j"){
      for(const G of getBases(r,o,x.b)){
        const [r,o,I_b]=G, known=[r,combine(o,I_b,k)];
        for(const z of solve(x.a,...known).values())for(const [F,H] of lift(G,known,z)){
          stats.merges++;
          const [r,o,I_b]=F,I_a=H[2], O_b=combine(o,I_a,k), goal=key(norm(r,O_b,I_b));
          for(const b of solve(x.b,r,O_b).values())if(!(b.M&z.M)&&key([b.r,b.o,b.i])===goal){
            stats.joins++;
            const P=Array(b.w.length+z.w.length-1).fill(0n);
            for(let i=0;i<b.w.length;i++)for(let j=0;j<z.w.length;j++)P[i+j]+=b.w[i]*z.w[j];
            put(b.M|z.M,[r,o,combine(I_a,I_b,k)],P,levels([...F,...H]).length,0,b.h+z.h);
          }
        }
      }
    }else throw Error("bad node");
    memoX.set(K,S);stats.records+=S.size;return S;
  }
  const z=[...solve(T,[],[]).values()][0];
  if(mode==="spectrum")return {coefficients:z?.w??[],stats};
  if(mode==="maximum")return {optimum:z?.h??null,count:z?.w[0]??0n,stats};
  return {count:z?.w[0]??0n,stats};
}
module.exports={counter};
