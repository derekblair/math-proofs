function input(Q,E,M){
 const V=Q*2;if(M.length!==Q||E.length!==3*Q)throw Error("bad sizes");
 const ms=new Set(M), pairs=M.map(i=>E[i]), own=new Int16Array(V).fill(-1), I=Array.from({length:V},()=>[]);
 for(let i=0;i<Q;i++)for(const v of pairs[i]){if(own[v]>=0)throw Error("M overlaps");own[v]=i}
 const es=new Set();
 for(let e=0;e<E.length;e++){const [u,v]=E[e];if(u===v||es.has(Math.min(u,v)+":"+Math.max(u,v)))throw Error("not simple");es.add(Math.min(u,v)+":"+Math.max(u,v));I[u].push(e);I[v].push(e);}
 if(I.some(a=>a.length!==3))throw Error("not cubic");
 const S=Array.from({length:Q},()=>new Set()), B=pairs.map(([u,v])=>[...I[u],...I[v]].filter(j=>!ms.has(j)));
 for(let e=0;e<E.length;e++)if(!ms.has(e)){const [u,v]=E[e],a=own[u],b=own[v];S[a].add(b);S[b].add(a);}
 return {Q,V,E,M,pairs,own,I,S,B};
}

function dcount(G,order){
 const {Q,V,E,M,pairs,own,I,S,B}=G, loc=Array(Q);
 for(let i=0;i<Q;i++){const [p,q]=pairs[i];loc[i]=[];for(let t=0;t<16;t++){const bits=B[i].map((e,j)=>t>>j&1);
   if(bits.reduce((x,y)=>x^y))continue;
   const dp=bits[0]+bits[1],dq=bits[2]+bits[3],mi=dp&1,up=+(dp+mi===2),uq=+(dq+mi===2);
   if(!(up|uq))continue;
   const choices=B[i].map((e,j)=>[e,bits[j],j<2?up:uq,j<2?p:q]);
   loc[i].push({choices,mi,up,uq,w:mi===0&&up&&uq?2n:1n});}}
 const put=(map,s,w)=>{const key=JSON.stringify(s);map.set(key,(map.get(key)||0n)+w);};
 let states=new Map([[JSON.stringify([[],[],0]),1n]]), seen=new Set(), peak=1, transitions=0;
 for(const i of order){const [p,q]=pairs[i], added=new Map();
  for(const [key,aw] of states){const [front,pa,already]=JSON.parse(key), prev=new Map(front.map(([a,b,c])=>[a,[b,c]]));
   for(const {choices,mi,w} of loc[i]){
    const fresh=new Map(prev), A=new Map(); let bw=aw*w, bad=false;
    function helper(s,t){if(!A.has(s))A.set(s,[]);if(!A.has(t))A.set(t,[]);A.get(s).push(t);A.get(t).push(s);}
    for(const [s,t] of pa)helper(s,t);
    if(mi)helper(-1-p,-1-q);
    for(const [e,b,o,v] of choices){
      if(prev.has(e)){const [bb,ob]=prev.get(e);if(b!==bb||!(o|ob)){bad=true;break;}fresh.delete(e);if(!b&&o&&ob)bw*=2n;}
      else fresh.set(e,[b,o]);
      if(b)helper(-1-v,e);
    }
    if(bad)continue;
    let closed=already; const npa=[], visited=new Set();
    for(const node of A.keys())if(!visited.has(node)){
     const stack=[node], ends=[];visited.add(node);
     for(let j=0;j<stack.length;j++){const a=stack[j];if(A.get(a).length===1)ends.push(a); else if(A.get(a).length!==2)throw Error("degree");
       for(const b of A.get(a))if(!visited.has(b)){visited.add(b);stack.push(b);}}
     if(ends.length===0)closed++;
     else {if(ends.length!==2||ends.some(x=>x<0||!fresh.has(x)))throw Error("pair invariant");npa.push(ends.sort((a,b)=>a-b));}
    }
    if(closed>1||closed&&npa.length)continue;
    const nf=[...fresh].sort((a,b)=>a[0]-b[0]).map(([e,[b,o]])=>[e,b,o]);npa.sort((a,b)=>a[0]-b[0]); put(added,[nf,npa,closed],bw);transitions++;
   }
  }
  seen.add(i);states=added;peak=Math.max(peak,states.size);
 }
 return {cnt:states.get("[[],[],1]")||0n,peak,transitions};
}

function cyc(G,line=false){
 const {V,E,I}=G,N=line?E.length:V, adj=Array.from({length:N},()=>[]);if(line){for(const ii of I)for(let i=0;i<ii.length;i++)for(let j=i+1;j<ii.length;j++){adj[ii[i]].push(ii[j]);adj[ii[j]].push(ii[i]);}}
 else for(const [u,v] of E){adj[u].push(v);adj[v].push(u);}
 let count=0n, raw=0,calls=0, visits=new Uint8Array(N);
 function f(path,s,v){
   calls++;
   for(const a of adj[v]){
     if(a===s){if(path.length<3||path[1]>v||line&&path.length!==N)continue;
      if(line){count++;raw++;continue;}
      if(E.some(([u,v])=>!(visits[u]|visits[v])))continue;
      const chord=E.filter(([u,v])=>visits[u]&&visits[v]).length-path.length;count+=1n<<BigInt(chord);raw++;continue;}
     if(a<s||visits[a])continue;visits[a]=1;path.push(a);f(path,s,a);path.pop();visits[a]=0;
   }
 }
 for(let s=0;s<(line?1:N);s++){visits[s]=1;f([s],s,s);visits[s]=0;}
 return {count,raw,calls};
}

function maskCount(G,exLeaves){
 const {Q,V,E,M,pairs,own,I,S,B}=G;
 const T=new Set(), order=[], P=new Int16Array(Q).fill(-1);P[0]=-2;order.push(0);
 for(let a=0;a<order.length;a++){const i=order[a];for(const e of B[i]){const [u,v]=E[e],j=own[u]===i?own[v]:own[u];if(P[j]===-1){P[j]=e;T.add(e);order.push(j);}}}
 const X=new Set(M), Qc=E.map((_,e)=>e).filter(e=>!T.has(e)&&!X.has(e)), parity=new Uint8Array(Q), U=new Uint8Array(E.length), A=Array.from({length:V},()=>[]);
 const blocks=[], used=new Set();let ordinary=0;
 if(exLeaves) for(const i of exLeaves){const z=B[i].filter(e=>!T.has(e));if(z.length!==3||z.some(e=>used.has(e)))throw Error("not independent leaves of BFS tree");
  blocks.push([z,1]);z.forEach(e=>used.add(e));}
 for(const e of Qc)if(!used.has(e)){blocks.push([[e],0]);ordinary++;}
 let cnt=0n,raw=0,leaves=0;
 function last(){
  leaves++;
  parity.fill(0);
  for(const e of Qc)if(U[e])for(const v of E[e])parity[own[v]]^=1;
  for(let a=Q-1;a>0;a--){const i=order[a],e=P[i], [u,v]=E[e];U[e]=parity[i];parity[own[u]^own[v]^i]^=parity[i];}
  for(let i=0;i<Q;i++)U[M[i]]=U[B[i][0]]^U[B[i][1]];
  for(const a of A)a.length=0;
  E.forEach(([u,v],i)=>{if(U[i]){A[u].push(v);A[v].push(u);}});
  let chord=0;
  for(let i=0;i<E.length;i++)if(!U[i]){const [u,v]=E[i],a=A[u].length,b=A[v].length;if(!(a|b))return;if(a&&b)chord++;}
  const act=A.filter(a=>a.length).length, s=A.findIndex(a=>a.length);if(s<0)return;let i=s,p=-1,j=0;do{const a=A[i],v=a[0]!==p?a[0]:a[1];p=i;i=v;j++}while(i!==s);
  if(j===act){cnt+=1n<<BigInt(chord);raw++;}
 }
 function dfs(i){if(i===blocks.length){last();return}const [es,min]=blocks[i];for(let t=min;t<1<<es.length;t++){es.forEach((e,k)=>U[e]=t>>k&1);dfs(i+1);}}
 dfs(0);
 return {cnt,raw,leaves,ordinary,pruned:blocks.length-ordinary};
}

function matchingRoot(perm){
 const q=perm.length,E=[],M=[];for(let i=0;i<q;i++){M.push(E.length);E.push([i,q+perm[i]]);}
 for(let i=0;i<q;i++)E.push([i,(i+1)%q],[q+i,q+(i+1)%q]);
 return input(q,E,M);
}

function runSunAudit(){
 const stringify=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v);
 let seed=4381;function rand(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
 let tests=0, dpT=0, rootCalls=0, lineCalls=0, directLine=0, weightedTotal=0n, countOfRoots=0, maxDP=0;
 let examples=[];
 for(let q=3;q<=10;q++){for(let d=0;d<18;d++){
  if(d>7&&q>=9)continue;
  const p=Array.from({length:q},(_,i)=>i);if(d!==0)for(let i=q-1;i>0;i--){const j=rand(i+1);[p[i],p[j]]=[p[j],p[i]];}
  const G=matchingRoot(p), enc=[...Array(q).keys()], D=dcount(G,enc), C=cyc(G), Z=maskCount(G);
  if(Z.cnt!==D.cnt||Z.cnt!==C.count||C.raw!==Z.raw)throw Error("independent totals differ");
  if(q<=4){const L=cyc(G,true);if(L.count!==C.count)throw Error("literal line graph differs");lineCalls+=L.calls;directLine++;}
  if(d===0)examples.push({q,count:D.cnt,raw:C.raw,peak:D.peak});
  dpT+=D.transitions;rootCalls+=C.calls;weightedTotal+=C.count; tests++;countOfRoots+=C.raw;maxDP=Math.max(maxDP,D.peak);
 }}
 return stringify({tests,directLine,dpT,rootCalls,lineCalls,countOfRoots,weightedTotal,maxDP,examples});
}

function regions(G,order){
 const {Q,V,E,M,pairs,own,I,S,B}=G, loc=Array(Q);
 for(let i=0;i<Q;i++){const [p,q]=pairs[i];loc[i]=[];for(let t=0;t<16;t++){const bits=B[i].map((e,j)=>t>>j&1);
   if(bits.reduce((x,y)=>x^y))continue;
   const dp=bits[0]+bits[1],dq=bits[2]+bits[3],mi=dp&1,up=+(dp+mi===2),uq=+(dq+mi===2);
   if(!(up|uq))continue;
   const choices=B[i].map((e,j)=>[e,bits[j],j<2?up:uq,j<2?p:q]);
   loc[i].push({choices,mi,up,uq,w:mi===0&&up&&uq?2n:1n});}}
 const put=(map,s,w)=>{const key=JSON.stringify(s);map.set(key,(map.get(key)||0n)+w);};
 let states=new Map([[JSON.stringify([[],[],0]),1n]]), seen=new Set(), peak=1, transitions=0;
 for(const i of order){const [p,q]=pairs[i], added=new Map();
  for(const [key,aw] of states){const [front,pa,already]=JSON.parse(key), prev=new Map(front.map(([a,b,c])=>[a,[b,c]]));
   for(const {choices,mi,w} of loc[i]){
    const fresh=new Map(prev), A=new Map(); let bw=aw*w, bad=false;
    function helper(s,t){if(!A.has(s))A.set(s,[]);if(!A.has(t))A.set(t,[]);A.get(s).push(t);A.get(t).push(s);}
    for(const [s,t] of pa)helper(s,t);
    if(mi)helper(-1-p,-1-q);
    for(const [e,b,o,v] of choices){
      if(prev.has(e)){const [bb,ob]=prev.get(e);if(b!==bb||!(o|ob)){bad=true;break;}fresh.delete(e);if(!b&&o&&ob)bw*=2n;}
      else fresh.set(e,[b,o]);
      if(b)helper(-1-v,e);
    }
    if(bad)continue;
    let closed=already; const npa=[], visited=new Set();
    for(const node of A.keys())if(!visited.has(node)){
     const stack=[node], ends=[];visited.add(node);
     for(let j=0;j<stack.length;j++){const a=stack[j];if(A.get(a).length===1)ends.push(a); else if(A.get(a).length!==2)throw Error("degree");
       for(const b of A.get(a))if(!visited.has(b)){visited.add(b);stack.push(b);}}
     if(ends.length===0)closed++;
     else {if(ends.length!==2||ends.some(x=>x<0||!fresh.has(x)))throw Error("pair invariant");npa.push(ends.sort((a,b)=>a-b));}
    }
    if(closed>1||closed&&npa.length)continue;
    const nf=[...fresh].sort((a,b)=>a[0]-b[0]).map(([e,[b,o]])=>[e,b,o]);npa.sort((a,b)=>a[0]-b[0]); put(added,[nf,npa,closed],bw);transitions++;
   }
  }
  seen.add(i);states=added;peak=Math.max(peak,states.size);
 }
 return {states,peak,transitions};
}


function splitCount(G){
 const {Q,S,E,own}=G, seen=new Set(), blocks=[], kp=[];
 for(let i=0;i<Q;i++)if(S[i].size!==2){blocks.push([i]);seen.add(i);kp.push(i);}
 const high=new Set(kp);
 for(let i=0;i<Q;i++)if(!seen.has(i)){
  const b=[i];seen.add(i);
  for(let n=0;n<b.length;n++)for(const j of S[b[n]])if(!seen.has(j)){b.push(j);seen.add(j);}
  blocks.push(b);
 }
 // Order each path/cycle region monotonically, so articulation/frontier widths remain constant.
 for(let i=kp.length;i<blocks.length;i++){
  const set=new Set(blocks[i]), st=blocks[i].find(v=>[...S[v]].filter(u=>set.has(u)).length<2)??blocks[i][0];
  let v=st, path=[];const done=new Set();
  while(v!==undefined){path.push(v);done.add(v);v=[...S[v]].find(u=>set.has(u)&&!done.has(u));}
  if(path.length!==set.size)throw Error("bad path order"); blocks[i]=path;
 }
 const tables=blocks.map((b,i)=>[...regions(G,b).states].map(([s,w])=>[...JSON.parse(s),w]));
 const picked=[];let rawLeaves=0, acc=0n, steps=0;
 function dive(i,ed,W,closed) {
  if(i===tables.length){
   if(ed.size)throw Error("incomplete edges");
   rawLeaves++;const A=new Map();
   for(const pa of picked)for(const [u,v] of pa){if(!A.has(u))A.set(u,[]);if(!A.has(v))A.set(v,[]);A.get(u).push(v);A.get(v).push(u);}
   const F=new Set();for(const u of A.keys())if(!F.has(u)){
    if(++closed>1)return;const z=[u];F.add(u);
    for(let j=0;j<z.length;j++){if(A.get(z[j]).length!==2)throw Error("after joining ports expected cycle");for(const v of A.get(z[j]))if(!F.has(v)){F.add(v);z.push(v);}}
   }
   if(closed===1)acc+=W; return;
  }
  for(const [front,pa,c,w] of tables[i]){
   steps++;if(closed+c>1)continue;
   let z=new Map(ed),v=W*w,good=true;
   for(const [e,s,o] of front){if(z.has(e)){const [ss,oo]=z.get(e);if(ss!==s||!(oo|o)){good=false;break;}
     if(!s&&o&&oo)v*=2n;z.delete(e);}else z.set(e,[s,o]);}
   if(good){picked.push(pa);dive(i+1,z,v,closed+c);picked.pop();}
  }
 }
 dive(0,new Map(),1n,0);
 return {cnt:acc,rawLeaves,steps,k:kp.length,paths:blocks.length-kp.length};
}
console.log(runSunAudit());
const ex=[];let runs=0,st=0,last=692;
for(let q=3;q<=12;q++)for(let j=0;j<6;j++){
 const p=Array.from({length:q},(_,i)=>i);
 if(j){const swaps=j===1?1:j===2?2:q;for(let t=0;t<swaps;t++){last=(Math.imul(last,1664525)+1013904223)>>>0;const a=last%q;last=(Math.imul(last,1664525)+1013904223)>>>0;const b=(last>>>10)%q;[p[a],p[b]]=[p[b],p[a]];}}
 const G=matchingRoot(p),x=splitCount(G),y=maskCount(G);
 if(x.cnt!==y.cnt)throw Error("path signature mismatch");
 if(j===0||j===1)ex.push([q,j,x.k,x.paths,String(x.cnt)]);
 runs++;st+=x.steps;
} console.log(JSON.stringify({runs,st,ex}));

let pruneTests=0, pruned=0, omitted=0, config=0,seed=30491; 
for(let q=4;q<=15;q++)for(let s=0;s<7;s++){
 const p=Array.from({length:q},(_,i)=>i);for(let i=q-1;i>0;i--){seed=(Math.imul(seed,1664525)+1013904223)>>>0;const j=(seed>>>12)%(i+1);[p[i],p[j]]=[p[j],p[i]];}
 const G=matchingRoot(p), {B,E,own,S}=G, seen=new Set([0]),order=[0], deg=Array(q).fill(0);
 for(let a=0;a<order.length;a++){const i=order[a];for(const e of B[i]){const [u,v]=E[e],j=own[u]===i?own[v]:own[u];if(!seen.has(j)){seen.add(j);order.push(j);deg[i]++;deg[j]++;}}}
 const L=[];for(let i=0;i<q;i++)if(deg[i]===1&&!L.some(j=>S[i].has(j)))L.push(i);
 const d=maskCount(G,L),z=maskCount(G);
 if(d.cnt!==z.cnt||d.raw!==z.raw||d.leaves!==7**L.length*2**(q+1-3*L.length))throw Error("leaf pruning mismatch");
 pruneTests++;pruned+=L.length;omitted+=z.leaves-d.leaves;config+=d.leaves;
}
console.log(JSON.stringify({pruneTests,pruned,omitted,config}));