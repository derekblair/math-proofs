'use strict';
// Deterministic cover completion and independent double-switch repair audits.
function liftAudit(n,g,seed,deterministic=false){
 const w=[0,2,5,6,2,1,3,2,4,3,6,4,5,0,1,6,0,3,5,1,4],L=w.length,m=7;
 const alt=[0,21,16,15,14,13,12,11,10,9,8,7,23,1,2,3,4,5,6,24,17,18,19,20], canon=w.map((_,i)=>i);
 const NL=7*n, NE=L*n;
 function rand(a){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%a;}
 const perm=()=>{const p=Int32Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){const j=rand(i+1);[p[i],p[j]]=[p[j],p[i]];}return p;};
 const inv=p=>{const q=new Int32Array(n);for(let i=0;i<n;i++)q[p[i]]=i;return q;};
 const single=()=>{const p=perm(),q=new Int32Array(n);for(let i=0;i<n;i++)q[p[i]]=p[(i+1)%n];return q;};
 const schedule=z=>z.flatMap((u,i)=>{const v=z[(i+1)%z.length];if(u>=L||v>=L)return [];if((u+1)%L===v)return [[u,1]];if((v+1)%L===u)return [[v,-1]];throw Error("root walk not legal")});
 const C=schedule(canon),D=schedule(alt),isD=new Set(D.map(([e])=>e));
 const P=w.map(perm);let I=P.map(inv);
 const apply=(list,x)=>list.reduce((y,[e,s])=>s>0?P[e][y]:I[e][y],x);
 function impose(C,e,target){
  const i=C.findIndex(([f])=>f===e),prefix=C.slice(0,i),suffix=C.slice(i+1),dir=C[i][1];
  const h=inv(Int32Array.from({length:n},(_,j)=>apply(suffix,j))),Q=new Int32Array(n);
  for(let a=0;a<n;a++)Q[apply(prefix,a)]=h[target[a]];
  P[e]=dir>0?Q:inv(Q); I[e]=inv(P[e]);
 }

 function buildDeterministic(){
  const B=1+6*(5**(g-1)-1)/4;if(n<4*B+1)throw Error("outside deterministic guarantee");
  const A=Array.from({length:NL},()=>[]);
  for(let j=0;j<L;j++){P[j].fill(-1);I[j].fill(-1);}
  const vtx=(e,s,side)=>w[(e+side)%L]*n+s;
  const connect=(e,s,t)=>{
   if(P[e][s]!==-1||I[e][t]!==-1)throw Error("match conflict");
   P[e][s]=t;I[e][t]=s;const a=vtx(e,s,0),b=vtx(e,t,1);A[a].push(b);A[b].push(a);
  };
  const disconnect=(e,s,t)=>{
   const a=vtx(e,s,0),b=vtx(e,t,1);
   P[e][s]=-1;I[e][t]=-1;A[a].splice(A[a].indexOf(b),1);A[b].splice(A[b].indexOf(a),1);
  };
  const stamp=new Int32Array(NL);let st=0;
  function block(v){
   st++;const q=v.slice(),lv=v.map(()=>0);for(const a of q)stamp[a]=st;
   for(let i=0;i<q.length;i++){if(lv[i]===g-1)continue;for(const a of A[q[i]])if(stamp[a]!==st){stamp[a]=st;q.push(a);lv.push(lv[i]+1);}}
  }
  let direct=0,augment=0;
  for(let e=0;e<L;e++){
   const free=new Set(Int32Array.from({length:n},(_,i)=>i));
   for(let s=0;s<n;s++){
    const a=vtx(e,s,0);block([a]);
    let t=-1;for(const j of free)if(stamp[vtx(e,j,1)]!==st){t=j;break;}
    if(t!==-1){connect(e,s,t);free.delete(t);direct++;continue;}
    t=free.values().next().value;block([a,vtx(e,t,1)]);
    let j=-1;
    for(let h=0;h<s;h++){const k=P[e][h];if(k!==-1&&stamp[vtx(e,h,0)]!==st&&stamp[vtx(e,k,1)]!==st){j=h;break;}}
    if(j===-1)throw Error("no deterministic augment partner");
    const k=P[e][j];disconnect(e,j,k);connect(e,s,k);connect(e,j,t);free.delete(t);augment++;
   }
  }
  const merges=[];
  for(const [T,e] of [[D,1],[C,0]]){
    const cls=new Int32Array(n).fill(-1),parent=new Int32Array(n),count=new Int32Array(n);let components=0,ops=0;
    const find=i=>{while(parent[i]!==i){parent[i]=parent[parent[i]];i=parent[i];}return i;};
    const scanned=new Uint8Array(n);
    for(let seed=0;seed<n;seed++)if(!scanned[seed]){
     let x=seed;const id=components++;
     parent[id]=id;
     do{
      if(scanned[x])throw Error("orbit crossed");scanned[x]=1;
      for(const [j,s] of T){
       if(s>0){if(j===e){cls[x]=id;count[id]++;}x=P[j][x];}
       else {x=I[j][x];if(j===e){cls[x]=id;count[id]++;}}
      }
     }while(x!==seed);
    }
    if(cls.some(a=>a<0))throw Error("pivot coverage");
    while(ops+1<components){
     let a=-1,qa=-1;
     for(let i=0;i<n;i++){const p=find(cls[i]);if(count[p]<=n/2){a=i;qa=p;break;}}
     const t=P[e][a];block([vtx(e,a,0),vtx(e,t,1)]);
     let b=-1,qb=-1;
     for(let i=0;i<n;i++)if(find(cls[i])!==qa&&stamp[vtx(e,i,0)]!==st&&stamp[vtx(e,P[e][i],1)]!==st){b=i;qb=find(cls[i]);break;}
     if(b<0)throw Error("no deterministic merge partner");
     const s=P[e][b];disconnect(e,a,t);disconnect(e,b,s);connect(e,a,s);connect(e,b,t);
     parent[qb]=qa;count[qa]+=count[qb];count[qb]=0;ops++;
    }
    merges.push({pivot:e,components,ops});
  }
  return {B,direct,augment,merges};
 }
 const build=deterministic?buildDeterministic():(impose(D,1,single()),impose(C,0,single()),null);
 const rank=(C,e)=>{
  let x=0;const R=new Int32Array(n).fill(-1);
  for(let i=0;i<n;i++){
   for(const [j,s] of C){
    if(s>0){if(j===e){if(R[x]>=0)throw Error("not single positive");R[x]=i;}x=P[j][x];}
    else {x=I[j][x];if(j===e){if(R[x]>=0)throw Error("not single negative");R[x]=i;}}
   }
   if(!x&&i+1<n)throw Error("not single (prefix)");
  }
  if(x)throw Error("not closed");return R;
 };
 function graph(){
  const A=Array.from({length:NL},()=>[]),U=new Int32Array(NE),V=new Int32Array(NE);
  for(let j=0;j<L;j++)for(let s=0;s<n;s++){
   const u=w[j]*n+s,v=w[(j+1)%L]*n+P[j][s],e=j*n+s;U[e]=u;V[e]=v;A[u].push([v,e]);A[v].push([u,e]);
  }return {A,U,V};
 }
 function short(G,lim=g){
  const out=[],Vd=new Uint8Array(NL),pp=[],ed=[];
  let s=-1;
  function f(u,k){Vd[u]=1;pp.push(u);for(const [v,e] of G.A[u]){
   if(v===s){if(k>=2&&k+1<lim&&pp[1]<u)out.push([...ed,e]);continue;}
   if(v<s||Vd[v]||k+1>=lim-1)continue;ed.push(e);f(v,k+1);ed.pop();
  }pp.pop();Vd[u]=0;}
  for(s=0;s<NL;s++)f(s,0);return out;
 }
 function rootedOrder(z){
  let x=0;
  const out=[];
  for(let k=0;k<n;k++)for(let i=0;i<z.length;i++){
   const u=z[i],v=z[(i+1)%z.length];out.push(u*n+x);
   if(u<L&&v<L){if((u+1)%L===v){x=P[u][x];}else if((v+1)%L===u){x=I[v][x];}else throw Error("invalid root edge");}
   else if((u>=L&&w[v]!==u-L)||(v>=L&&w[u]!==v-L))throw Error("spoke wrong");
  }
  if(x||new Set(out).size!==out.length)throw Error("root cycle not simple or closed");
  return out;
 }
 function lineCycles(){
  const end=[],rootMap=new Map();
  const key=(a,b)=>Math.min(a,b)+":"+Math.max(a,b);
  for(let i=0;i<L;i++)for(let s=0;s<n;s++){end.push([i*n+s,((i+1)%L)*n+P[i][s]]);}
  for(let i=0;i<L;i++)for(let s=0;s<n;s++)end.push([i*n+s,(L+w[i])*n+s]);
  for(let i=0;i<end.length;i++){const [a,b]=end[i];rootMap.set(key(a,b),i);}
  function line(z){
   const a=rootedOrder(z),A=new Set(a),b=a.map((x,i)=>rootMap.get(key(x,a[(i+1)%a.length]))),C=new Set(b),slots=new Map(),line=[];
   if(b.some(i=>i===undefined)||C.size!==b.length)throw Error("invalid root edges");
   for(let j=0;j<end.length;j++)if(!C.has(j)){
    const [u,v]=end[j],x=A.has(u)?u:A.has(v)?v:-1;
    if(x<0||slots.has(x))throw Error("non-dominating or slot conflict");slots.set(x,j);
   }
   for(let i=0;i<b.length;i++){if(slots.has(a[i]))line.push(slots.get(a[i]));line.push(b[i]);}
   if(line.length!==end.length||new Set(line).size!==end.length)throw Error("not a Hamilton roster");
   for(let i=0;i<line.length;i++){const u=end[line[i]],v=end[line[(i+1)%line.length]];if(!u.some(x=>v.includes(x)))throw Error("not a Hamilton step");}
   return new Set(line.map((x,i)=>key(x,line[(i+1)%line.length])));
  }
  const C=line(canon),D=line(alt),dist=[...C].filter(x=>!D.has(x)).length;if(dist!==6*n)throw Error("distance mismatch");return {distance:dist,lineOrderSize:C.size};
 }
 const liftBefore=lineCycles(),rankDCount=rank(D,1).length,rankCCount=rank(C,0).length;let G=graph(),cycles=short(G),total=cycles.length,round=0,withD=0;
 while(cycles.length){
  const target=cycles[0][0],j=Math.floor(target/n),candidate=target%n, dirty=new Set(cycles.flat()),blocked=new Uint8Array(NL),picked=[];
  function mark(e){
   const stack=[G.U[e],G.V[e]], d=[0,0],local=new Set(stack);
   for(let i=0;i<stack.length;i++){const a=stack[i];blocked[a]=1;if(d[i]===g-1)continue;
    for(const [b] of G.A[a])if(!local.has(b)){local.add(b);stack.push(b);d.push(d[i]+1);}
   }
  }
  mark(target);
  for(let s=0;s<n&&picked.length<5;s++){const e=j*n+s;if(dirty.has(e)||blocked[G.U[e]]||blocked[G.V[e]])continue;picked.push(s);mark(e);}
  if(picked.length<5)throw Error("too few partners at round "+round+", edge "+j+" : "+picked.length);
  const r=rank(C,j),S=isD.has(j)?rank(D,j):null;
  function order(R){return picked.slice().sort((a,b)=>((R[a]-R[candidate]+n)%n)-((R[b]-R[candidate]+n)%n));}
  const p=order(r),label=S?new Map(order(S).map((x,i)=>[x,i])):null;
  let match=null;
  for(let a=0;a<3;a++)for(let b=a+1;b<4;b++)for(let c=b+1;c<5;c++){
   if(match)continue;if(label){const x=label.get(p[a]),y=label.get(p[b]),z=label.get(p[c]);if(!(x<y&&y<z)&&!(x>y&&y>z))continue;}
   match=[candidate,p[b],p[a],p[c]];
  }
  if(!match)throw Error("Erdos-Szekeres failed");
  const [a,b,c,d]=match;
  [P[j][a],P[j][b]]=[P[j][b],P[j][a]];[P[j][c],P[j][d]]=[P[j][d],P[j][c]];
  I[j]=inv(P[j]);rank(C,j);if(S){rank(D,j);withD++;}
  const removed=new Set(match.map(s=>j*n+s));cycles=cycles.filter(h=>!h.some(e=>removed.has(e)));G=graph();round++;
 }

 function shortestWitness(Q){
  const R=rootedOrder(canon), size=R.length,pos=new Int32Array(size);
  for(let i=0;i<size;i++)pos[R[i]]=i;
  const tests=short(Q,g+1);let good=0,ex=null;
  for(const F of tests){
   const cuts=F.map(e=>pos[e]).sort((a,b)=>a-b), cs=new Set(cuts);
   if(cuts.length!==g||cuts.some(i=>cs.has((i+1)%size)))continue;
   const stars=new Map(),tag=x=>w[Math.floor(x/n)]*n+x%n;
   const incident=(s,a)=>{if(!stars.has(s))stars.set(s,[]);stars.get(s).push(a);};
   const G=Array.from({length:2*g},()=>[]);
   const link=(a,b)=>{G[a].push(b);G[b].push(a)};
   for(let i=0;i<g;i++){const k=cuts[i];incident(tag(R[k]),2*i);incident(tag(R[(k+1)%size]),2*i+1);link(2*i+1,2*((i+1)%g));}
   if([...stars.values()].some(a=>a.length!==2))throw Error("girth-cycle parity");
   for(const [a,b] of stars.values())link(a,b);
   const vis=new Set([0]),visit=[0];for(let i=0;i<visit.length;i++)for(const j of G[visit[i]])if(!vis.has(j)){vis.add(j);visit.push(j);}
   if(visit.length!==2*g)continue;
   good++;if(ex)continue;
   const u=Array.from({length:size+m*n},()=>[]),end=Array.from({length:2*size});
   function rootLink(a,b,e){u[a].push([b,e]);u[b].push([a,e]);}
   for(let i=0;i<size;i++){
     const a=R[i],b=R[(i+1)%size],c=size+tag(a);
     end[a]=[a,b];end[size+a]=[a,c];
     if(!cs.has(i))rootLink(a,b,a);
     const left=(i+size-1)%size;if(cs.has(i)!==cs.has(left))rootLink(a,c,size+a);
   }
   const act=u.filter(z=>z.length).length,path=[],es=[],pmarked=new Set();
   let x=0,prev=-1;
   do{
    path.push(x);if(u[x].length!==2)throw Error("not even");
    const [y,e]=u[x].find(([v])=>v!==prev);es.push(e);pmarked.add(e);prev=x;x=y;
   }while(x!==0&&path.length<=act);
   if(x!==0||act!==path.length||act!==size+g)throw Error("not connected dominating root");
   const V=new Set(path),slots=new Map(),H=[];
   for(let e=0;e<end.length;e++)if(!pmarked.has(e)){
    const [a,b]=end[e],x=V.has(a)?a:V.has(b)?b:-1;
    if(x<0||slots.has(x))throw Error("unused-slot violation");slots.set(x,e);
   }
   for(let i=0;i<path.length;i++){if(slots.has(path[i]))H.push(slots.get(path[i]));H.push(es[i]);}
   if(H.length!==2*size||new Set(H).size!==H.length)throw Error("not a Hamilton roster");
   const key=(u,v)=>Math.min(u,v)+":"+Math.max(u,v);
   const altEdges=new Set();
   for(let i=0;i<H.length;i++){const a=H[i],b=H[(i+1)%H.length];if(!end[a].some(v=>end[b].includes(v)))throw Error("nonadjacent line items");altEdges.add(key(a,b));}
   let dist=0;for(let i=0;i<size;i++){const c=R[i];if(!altEdges.has(key(size+c,c)))dist++;if(!altEdges.has(key(R[(i+size-1)%size],size+c)))dist++;}
   if(dist!==2*g)throw Error("not the closest");
   ex={removedRootEdgeIds:F,lineDistance:dist,rootSize:path.length};
  }
  return {degreeBoundGirthCycles:tests.length,closestPassingAtGirth:good,closestWitness:ex};
 }

 const after=short(G);if(after.length)throw Error("new short cycle");
 return {n,g,build,initialShort:total,round,withD,verifiedAfter:after.length,...shortestWitness(G),...lineCycles(),rootChecks:[rankDCount,rankCCount],liftBefore};
}
const instances=[[749,4,428389,true],[3749,5,986942,true],[1500,4,551029,false],[2300,4,715241,false],[6500,5,1869481,false]];
for(const args of instances){const r=liftAudit(...args); if(!args[3]&&r.closestWitness?.lineDistance!==2*args[1])throw Error('missing exact nearest fixture'); console.log(JSON.stringify(r));}
