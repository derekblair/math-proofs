// Exact coupled suffix-cone certificates for bounded-incomparability posets.
const assert=(b,m)=>{if(!b)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i),pc=x=>{let c=0;while(x){x&=x-1;c++;}return c;};
function prefixData(w,b){
 const m=w.length,pr=range(m).map(()=>0),pairs=[];
 for(let j=0;j<m;j++)for(let i=0;i<j;i++)if(j-i>b||!(w[i]>>(j-i-1)&1))pr[j]|=1<<i;else pairs.push([i,j]);
 const seen=new Set([0]),st=[0];for(let I of st)for(let j=0;j<m;j++)if(!(I>>j&1)&&!(pr[j]&~I)){let J=I|1<<j;if(!seen.has(J)){seen.add(J);st.push(J);}}
 st.sort((a,b)=>a-b);const pos=new Map(st.map((v,i)=>[v,i])),tr=st.map(I=>{let z=[];for(let j=0;j<m;j++)if(!(I>>j&1)&&!(pr[j]&~I))z.push({next:pos.get(I|1<<j),j,inv:pairs.flatMap(([i,k],p)=>k===j&&!(I>>i&1)?[p]:[])});return z;});
 const D=(b+1)/2,L=2*D,cross=[];
 for(let i=0;i<m;i++)for(let t=0;t<L;t++){let d=m+t-i;if(d<=b&&(w[i]>>(d-1)&1))cross.push([i,t]);}
 const tails=[];for(let t=1;t<L;t++)for(let s=0;s<t;s++)tails.push([s,t]);
 return {w,b,m,pr,pairs,st,tr,cross,tails};
}
function tailTypes(P,D){
 const {w,b,m}=P,L=2*D,all=(1<<m)-1,req=range(L).map(t=>{let z=0;for(let i=0;i<m;i++){let d=m+t-i;if(d>b||!(w[i]>>(d-1)&1))z|=1<<i;}return z;});
 let need=0;for(let t=0;t<L;t++)if(req[t]!==all)need=t+1;
 const adj=range(L).map(()=>0),deg=req.map(x=>m-pc(x));
 function edge(i,j){if(adj[i]>>j&1)return true;adj[i]|=1<<j;adj[j]|=1<<i;deg[i]++;deg[j]++;return deg[i]<=D&&deg[j]<=D;}
 for(let j=0;j<L;j++)for(let i=0;i<j;i++){
  // A known earlier comparable predecessor of i must not be incomparable to j if i<j.
  if(req[i]&~req[j])if(!edge(i,j))return [];
 }
 if(deg.some(x=>x>D))return [];
 let list=new Map,seq=[];
 function trial(t,used,go){
  let added=[],ok=true;
  for(let s=0;s<t;s++)if(!(used>>s&1)&&!(adj[s]>>t&1)){added.push(s);if(!edge(s,t)){ok=false;break;}}
  if(ok)go();
  for(let s of added){adj[s]^=1<<t;adj[t]^=1<<s;deg[s]--;deg[t]--;}
  return ok;
 }
 function add(stop=-1){const r=seq.slice(),o=stop<0?r:r.concat(stop);list.set(o.join(',')+'|'+r.length,{r,o,req:r.map(t=>req[t])});}
 function rec(used){
  const k=seq.length;if(k===D){add();return;}
  if(k>=need&&used===(1<<k)-1)add(); // possible short completion ending here
  for(let t=0;t<=Math.min(L-1,k+D);t++)if(!(used>>t&1)&&req[t]===all)trial(t,used,()=>add(t));
  for(let t=0;t<=Math.min(L-1,k+D);t++)if(!(used>>t&1)&&req[t]!==all)trial(t,used,()=>{seq.push(t);rec(used|1<<t);seq.pop();});
 }
 rec(0);return [...list.values()];
}
function signs(P,type){const req=type.req;
 const q=req.length+1,N=P.st.length,F=Array(N*q).fill(0n),B=Array(N*q).fill(0n);F[0]=1n;B[N*q-1]=1n;
 for(let a=0;a<N;a++)for(let k=0;k<q;k++){
  let f=F[a*q+k];if(!f)continue;
  if(k+1<q&&!(req[k]&~P.st[a]))F[a*q+k+1]+=f;
  for(const e of P.tr[a])F[e.next*q+k]+=f;
 }
 for(let a=N-1;a>=0;a--)for(let k=q-1;k>=0;k--){
  const j=a*q+k;if(j===N*q-1)continue;
  let x=0n;if(k+1<q&&!(req[k]&~P.st[a]))x+=B[j+1];for(let e of P.tr[a])x+=B[e.next*q+k];B[j]=x;
 }
 const E=B[0];assert(E===F[N*q-1]&&E>0n,'counts');let C=P.pairs.map(()=>0n);
 for(let a=0;a<N;a++)for(let e of P.tr[a])if(e.inv.length){
  let z=0n;for(let k=0;k<q;k++)z+=F[a*q+k]*B[e.next*q+k];for(let j of e.inv)C[j]+=z;
 }
 let X=P.cross.map(([i,t])=>{let k=type.r.indexOf(t);if(k<0)return 0n;let s=0n;for(let a=0;a<N;a++)if(!(P.st[a]>>i&1)&&!(req[k]&~P.st[a]))s+=F[a*q+k]*B[a*q+k+1];return s;});
 const T=P.tails.map(([s,t])=>{let it=type.o.indexOf(t),is=type.o.indexOf(s);return it>=0&&(is<0||it<is)?E:0n;});
 return {E,C,X,T,v:[...C,...X,...T].map(x=>3n*x-E)};
}
function separator(cols,pairs,stats){
 if(!cols.length)return true;
 const n=cols[0].v.length;
 if(cols.some(c=>c.v.every(v=>v<0n)))return false;
 for(let i=0;i<n;i++)if(cols.every(c=>c.v[i]>=0n)){stats.single++;return true;}
 const full=(1n<<BigInt(cols.length))-1n,cover=range(n).map(i=>cols.reduce((s,c,j)=>c.v[i]>=0n?s|1n<<BigInt(j):s,0n));
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
  if((cover[i]|cover[j])!==full)continue;
  let loN=0n,loD=1n,hiN=null,hiD=1n,ok=true;
  for(const {v} of cols){const a=v[i],b=v[j];if(a===0n){if(b<0n){ok=false;break;}}
   else if(a>0n){if(-b*loD>loN*a){loN=-b;loD=a;}}
   else{if(b<0n){ok=false;break;}if(hiN===null||b*hiD<hiN*(-a)){hiN=b;hiD=-a;}}
   if(hiN!==null&&loN*hiD>hiN*loD){ok=false;break;}
  }
  if(ok){assert(cols.every(c=>loN*c.v[i]+loD*c.v[j]>=0n),'dual');stats.two++;return true;}
 }
 // Numerical multiplicative weights proposes a rational certificate; only exact check prunes.
 const norm=cols.map(c=>c.v.map(x=>Number(x)/Number(c.E)));
 const w=Array(n).fill(1),sum=Array(n).fill(0);let rounds=128;
 for(let t=0;t<rounds;t++){
  const Z=w.reduce((a,b)=>a+b,0);let p=w.map(x=>x/Z);p.forEach((x,i)=>sum[i]+=x);
  let worst=0,min=Infinity;for(let j=0;j<norm.length;j++){let s=0;for(let i=0;i<n;i++)s+=p[i]*norm[j][i];if(s<min){worst=j;min=s;}}
  if(min>=-1e-8||t===rounds-1||t%32===31){
   for(let S of [10,100,1000,10000,1000000,100000000]){
    for(let pp of [p,sum.map(x=>x/(t+1))]){const a=pp.map(x=>BigInt(Math.round(x*S)));if(a.some(x=>x>0n)&&cols.every(c=>c.v.reduce((s,v,i)=>s+v*a[i],0n)>=0n)){stats.multi++;return true;}}
   }
  }
  const r=norm[worst];for(let i=0;i<n;i++)w[i]*=Math.exp(0.2*r[i]);
  if(t%32===31){const M=Math.max(...w);for(let i=0;i<n;i++)w[i]/=M;}
 }
 return false;
}
function search(D,limit,cap){
 const b=2*D-1,alphabet=range(1<<b).filter(x=>pc(x)<=D);let halt=false,stats={D,visited:0,terminal:0,invalid:0,pruned:0,single:0,two:0,multi:0,tailColumns:0,typesMax:0,structural:0,groupCalls:0,groupTypes:0,groupPruned:0,depth:0,unresolved:0,examples:[]};
 function valid(w,c){let j=w.length,d=pc(c);for(let t=1;t<=Math.min(b,j);t++){let a=w[j-t];if(a>>(t-1)&1)d++;else for(let z=1;z<=b-t;z++)if(a>>(t+z-1)&1&&!(c>>(z-1)&1))return false;}return d<=D;}
 function pending(w){let n=w.length;for(let i=Math.max(0,n-b);i<n;i++)if(w[i]>>(n-i-1))return true;return false;}
 function prop(w){
  const m=w.length,n=m+b,vars=range(n).map(()=>new Int8Array(b).fill(-1));
  for(let i=0;i<m;i++)for(let d=1;d<=b;d++)vars[i][d-1]=w[i]>>(d-1)&1;
  let change=true;
  while(change){change=false;
   for(let i=Math.max(0,m-2*b);i<n;i++){let d=0,unknown=[];for(let j=Math.max(0,i-b);j<i;j++){let x=vars[j][i-j-1];if(x===1)d++;else if(x===-1)unknown.push([j,i-j-1]);}for(let j=i+1;j<Math.min(n,i+b+1);j++){let x=vars[i][j-i-1];if(x===1)d++;else if(x===-1)unknown.push([i,j-i-1]);}if(d>D)return null;if(d===D)for(let [u,v]of unknown){vars[u][v]=0;change=true;}}
   for(let i=Math.max(0,m-2*b);i<n;i++)for(let k=i+2;k<Math.min(n,i+b+1);k++){let a=vars[i][k-i-1];if(a===0)continue;for(let j=i+1;j<k;j++){let x=vars[i][j-i-1],y=vars[j][k-j-1];if(x===1||y===1)continue;if(a===1){if(x===0&&y===0)return null;if(x===0&&y===-1){vars[j][k-j-1]=1;change=true;}if(y===0&&x===-1){vars[i][j-i-1]=1;change=true;}}else if(x===0&&y===0){vars[i][k-i-1]=0;change=true;break;}}}
  }return [...vars[m]];
 }

 function structural(w){
  const m=w.length,cmp=(i,j)=>i<j&&(j-i>b||(i<m&&!(w[i]>>(j-i-1)&1)));
  for(let j=1;j<m;j++)for(let i=Math.max(0,j-b);i<j;i++)if(!cmp(i,j)){
   let A=[],B=[];
   for(let z=0;z<j;z++)if(cmp(z,j)&&!cmp(z,i))A.push(z);
   for(let z=i+1;z<=j+b;z++)if(cmp(i,z)&&!cmp(j,z))B.push(z);
   if(A.length+B.length===0)return true;
   if(i+1===j){let a=A.filter(x=>!A.some(y=>cmp(x,y))).length,bb=B.filter(x=>!B.some(y=>cmp(y,x))).length;if(a+bb<=1)return true;}
  }
  return false;
 }
 function go(w){
  if(halt)return;stats.visited++;stats.depth=Math.max(stats.depth,w.length);if(stats.visited>=cap){halt=true;return;}if(stats.visited%50000===0)console.log(JSON.stringify({progress:stats.visited,D,depth:stats.depth,pruned:stats.pruned,structural:stats.structural,tailColumns:stats.tailColumns}));
  if(structural(w)){stats.structural++;return;}let P=prefixData(w,b);
  if(!pending(w)){stats.terminal++;let s=signs(P,{r:[],o:[],req:[]});if(s.C.every(x=>3n*x<s.E)){stats.examples.push({counterexample:w,E:String(s.E)});halt=true;}return;}
  let forced=prop(w);if(!forced){stats.invalid++;return;}
  if(P.pairs.length||P.cross.length){
   let types=tailTypes(P,D);stats.typesMax=Math.max(stats.typesMax,types.length);
   let cols=[];let impossible=false;for(let t of types){let s=signs(P,t);stats.tailColumns++;cols.push(s);if(s.v.every(v=>v<0n)){impossible=true;break;}}
   if(!impossible){if(cols.length){const ids=range(cols[0].v.length).filter(i=>cols.some(c=>c.v[i]>=0n));cols=cols.map(c=>({E:c.E,v:ids.map(i=>c.v[i])}));}if(separator(cols,P.pairs,stats)){stats.pruned++;return;}}
  }
  if(w.length<=6&&stronger(P,D,stats)){stats.groupPruned++;return;}
  if(w.length>=limit){stats.unresolved++;if(stats.examples.length<3)stats.examples.push(w);return;}
  for(let c of alphabet){if(forced.every((z,i)=>z<0||z===(c>>i&1))&&valid(w,c))go(w.concat(c));if(halt)return;}
 }
 for(let c of alphabet)if(c)go([c]);return {...stats,halt,proved:!halt&&!stats.unresolved};
}


function fullTailTypes(P,D){
 const {w,b,m}=P,L=2*D,all=(1<<m)-1,req=range(L).map(t=>{let z=0;for(let i=0;i<m;i++){let d=m+t-i;if(d>b||!(w[i]>>(d-1)&1))z|=1<<i;}return z;});
 let need=0;for(let t=0;t<L;t++)if(req[t]!==all)need=t+1;
 const adj=range(L).map(()=>0),deg=req.map(x=>m-pc(x));
 function edge(i,j){if(adj[i]>>j&1)return true;adj[i]|=1<<j;adj[j]|=1<<i;deg[i]++;deg[j]++;return deg[i]<=D&&deg[j]<=D;}
 for(let j=0;j<L;j++)for(let i=0;i<j;i++){
  // A known earlier comparable predecessor of i must not be incomparable to j if i<j.
  if(req[i]&~req[j])if(!edge(i,j))return [];
 }
 if(deg.some(x=>x>D))return [];
 let list=new Map,seq=[];
 function trial(t,used,go){
  let added=[],ok=true;
  for(let s=0;s<t;s++)if(!(used>>s&1)&&!(adj[s]>>t&1)){added.push(s);if(!edge(s,t)){ok=false;break;}}
  if(ok)go();
  for(let s of added){adj[s]^=1<<t;adj[t]^=1<<s;deg[s]--;deg[t]--;}
  return ok;
 }
 function add(){const o=seq.slice(),r=[];for(let t of o){if(req[t]===all)break;r.push(t);}list.set(o.join(','),{r,o,req:r.map(t=>req[t])});}
 function rec(used){const k=seq.length;if(k===D){add();return;}if(k>=need&&used===(1<<k)-1)add();for(let t=0;t<=Math.min(L-1,k+D);t++)if(!(used>>t&1))trial(t,used,()=>{seq.push(t);rec(used|1<<t);seq.pop();});}
 rec(0);return [...list.values()];
}

function findDual(cols,stats){
 if(!cols.length)return [];
 const n=cols[0].v.length;
 if(cols.some(c=>c.v.every(v=>v<0n)))return null;
 for(let i=0;i<n;i++)if(cols.every(c=>c.v[i]>=0n)){stats.single++;return [[i,1n]];}
 const full=(1n<<BigInt(cols.length))-1n,cover=range(n).map(i=>cols.reduce((s,c,j)=>c.v[i]>=0n?s|1n<<BigInt(j):s,0n));
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
  if((cover[i]|cover[j])!==full)continue;
  let loN=0n,loD=1n,hiN=null,hiD=1n,ok=true;
  for(const {v} of cols){const a=v[i],b=v[j];if(a===0n){if(b<0n){ok=false;break;}}
   else if(a>0n){if(-b*loD>loN*a){loN=-b;loD=a;}}
   else{if(b<0n){ok=false;break;}if(hiN===null||b*hiD<hiN*(-a)){hiN=b;hiD=-a;}}
   if(hiN!==null&&loN*hiD>hiN*loD){ok=false;break;}
  }
  if(ok){assert(cols.every(c=>loN*c.v[i]+loD*c.v[j]>=0n),'dual');stats.two++;return [[i,loN],[j,loD]].filter(x=>x[1]>0n);}
 }
 // Numerical multiplicative weights proposes a rational certificate; only exact check prunes.
 const norm=cols.map(c=>c.v.map(x=>Number(x)/Number(c.E)));
 const w=Array(n).fill(1),sum=Array(n).fill(0);let rounds=128;
 for(let t=0;t<rounds;t++){
  const Z=w.reduce((a,b)=>a+b,0);let p=w.map(x=>x/Z);p.forEach((x,i)=>sum[i]+=x);
  let worst=0,min=Infinity;for(let j=0;j<norm.length;j++){let s=0;for(let i=0;i<n;i++)s+=p[i]*norm[j][i];if(s<min){worst=j;min=s;}}
  if(min>=-1e-8||t===rounds-1||t%32===31){
   for(let S of [10,100,1000,10000,1000000,100000000]){
    for(let pp of [p,sum.map(x=>x/(t+1))]){const a=pp.map(x=>BigInt(Math.round(x*S)));if(a.some(x=>x>0n)&&cols.every(c=>c.v.reduce((s,v,i)=>s+v*a[i],0n)>=0n)){stats.multi++;return a.flatMap((v,i)=>v>0n?[[i,v]]:[]);}}
   }
  }
  const r=norm[worst];for(let i=0;i<n;i++)w[i]*=Math.exp(0.2*r[i]);
  if(t%32===31){const M=Math.max(...w);for(let i=0;i<n;i++)w[i]/=M;}
 }
 return null;
}

function groupDownsets(P,D){
 const groups=new Map();
 for(let type of fullTailTypes(P,D)){const k=type.o.slice().sort((a,b)=>a-b).join(',');
  if(!groups.has(k))groups.set(k,[]);groups.get(k).push({o:type.o,...signs(P,type)});
 }
 return [...groups.values()].map(g=>{
  const ix=new Map(g.map((x,i)=>[x.o.join(','),i]));const req=t=>{let z=0;for(let i=0;i<P.m;i++){let d=P.m+t-i;if(d>P.b||!(P.w[i]>>(d-1)&1))z|=1<<i;}return z};
  g.forEach(x=>{x.down=[];for(let j=0;j+1<x.o.length;j++)if(x.o[j]>x.o[j+1]||(req(x.o[j])&~req(x.o[j+1]))!==0){let a=x.o.slice();[a[j],a[j+1]]=[a[j+1],a[j]];let k=ix.get(a.join(','));if(k!==undefined)x.down.push(k);else x.impossible=true;}});
  return g;
 });
}
function minClosure(g,lam){
 const n=g.length,S=n,T=n+1,A=Array.from({length:n+2},()=>[]);
 function e(a,b,c){let x={b,c,r:A[b].length},y={b:a,c:0n,r:A[a].length};A[a].push(x);A[b].push(y);}
 let w=g.map(x=>lam.reduce((s,[i,v])=>s+x.v[i]*v,0n)),neg=w.reduce((s,x)=>s+(x<0n?-x:0n),0n),INF=neg+1n;
 if(!neg)return null;
 for(let i=0;i<n;i++){if(w[i]<0n)e(S,i,-w[i]);if(w[i]>0n)e(i,T,w[i]);for(let j of g[i].down)e(i,j,INF);if(g[i].impossible)e(i,T,INF);}
 let flow=0n;while(true){let L=Array(n+2).fill(-1),q=[S];L[S]=0;for(const u of q)for(let x of A[u])if(x.c>0n&&L[x.b]<0){L[x.b]=L[u]+1;q.push(x.b);}if(L[T]<0){if(flow===neg)return null;let chosen=q.filter(x=>x<n);let z=chosen.reduce((a,i)=>a+w[i],0n);assert(z===flow-neg&&z<0n,'mincut');assert(chosen.every(i=>!g[i].impossible&&g[i].down.every(j=>L[j]>=0)),'closure');let v=g[0].v.map((_,i)=>chosen.reduce((s,j)=>s+g[j].v[i],0n)),E=chosen.reduce((s,j)=>s+g[j].E,0n);return{v,E,chosen};}
 let p=Array(n+2).fill(0);function dfs(u,c){if(u===T)return c;while(p[u]<A[u].length){let a=A[u][p[u]];if(a.c>0n&&L[a.b]===L[u]+1){let z=dfs(a.b,c<a.c?c:a.c);if(z>0n){a.c-=z;A[a.b][a.r].c+=z;return z;}}p[u]++;}return 0n;}while(true){let d=dfs(S,INF);if(!d)break;flow+=d;}if(flow===neg)return null;}
}
function stronger(P,D,stats){
 // Quick necessary condition: each natural sorted order must be legal whenever its ideal occurs,
 // but independent ideal weights may vanish, so the separator must cover all singleton sorted orders.
 let G=groupDownsets(P,D),cols=[];for(let g of G){let j=g.findIndex(x=>x.o.every((t,i)=>!i||x.o[i-1]<t));if(j<0)continue;let q=[j],Q=new Set(q),ok=true;for(let i of q){if(g[i].impossible){ok=false;break;}for(let z of g[i].down)if(!Q.has(z)){Q.add(z);q.push(z);}}if(ok)cols.push({E:q.reduce((a,i)=>a+g[i].E,0n),v:g[0].v.map((_,k)=>q.reduce((a,i)=>a+g[i].v[k],0n))});}stats.groupCalls++;stats.groupTypes+=G.reduce((s,g)=>s+g.length,0);
 if(!cols.length)return [];
 for(let k=0;k<24;k++){
  let L=findDual(cols,stats);if(!L)return null;
  let cuts=[];for(let g of G){let c=minClosure(g,L);if(c){let s=exactSaturation(g,L,10000);stats.satCalls=(stats.satCalls||0)+s.calls;if(s.status==='proved'){stats.satResolved=(stats.satResolved||0)+1;continue;}if(s.status==='negative'){let chosen=s.answer.chosen;c={chosen,E:chosen.reduce((a,i)=>a+g[i].E,0n),v:g[0].v.map((_,k)=>chosen.reduce((a,i)=>a+g[i].v[k],0n))};}cuts.push(c);}}
  if(!cuts.length)return L;
  cuts.sort((a,b)=>Number(L.reduce((s,[i,x])=>s+x*a.v[i],0n))/Number(a.E)-Number(L.reduce((s,[i,x])=>s+x*b.v[i],0n))/Number(b.E));
  cols.push(...cuts.slice(0,12));
 }
 return null;
}
function minConstrainedClosure(g,lam,required=[],forbidden=[]){
 const n=g.length,S=n,T=n+1,A=Array.from({length:n+2},()=>[]);
 function e(a,b,c){let x={b,c,r:A[b].length},y={b:a,c:0n,r:A[a].length};A[a].push(x);A[b].push(y);}
 let w=g.map(x=>lam.reduce((s,[i,v])=>s+x.v[i]*v,0n)),neg=w.reduce((s,x)=>s+(x<0n?-x:0n),0n),tot=w.reduce((s,x)=>s+(x<0n?-x:x),0n),INF=tot+1n;
 for(let i=0;i<n;i++){if(w[i]<0n)e(S,i,-w[i]);if(w[i]>0n)e(i,T,w[i]);for(let j of g[i].down)e(i,j,INF);if(g[i].impossible)e(i,T,INF);}
 for(let i of required)e(S,i,INF);for(let i of forbidden)e(i,T,INF);
 let flow=0n;while(true){let L=Array(n+2).fill(-1),q=[S];L[S]=0;for(const u of q)for(let x of A[u])if(x.c>0n&&L[x.b]<0){L[x.b]=L[u]+1;q.push(x.b);}if(L[T]<0){if(flow>=INF)return null;let chosen=q.filter(x=>x<n),z=chosen.reduce((a,i)=>a+w[i],0n);assert(z===flow-neg,'finite cut');assert(chosen.every(i=>!g[i].impossible&&g[i].down.every(j=>L[j]>=0))&&required.every(i=>L[i]>=0)&&forbidden.every(i=>L[i]<0),'closure constraint');return{chosen,z};}
 let p=Array(n+2).fill(0);function dfs(u,c){if(u===T)return c;while(p[u]<A[u].length){let a=A[u][p[u]];if(a.c>0n&&L[a.b]===L[u]+1){let z=dfs(a.b,c<a.c?c:a.c);if(z>0n){a.c-=z;A[a.b][a.r].c+=z;return z;}}p[u]++;}return 0n;}while(true){let d=dfs(S,INF);if(!d)break;flow+=d;}if(flow>=INF)return null;}
}
function exactSaturation(g,lam,cap=50000){
 const labels=g[0].o.slice().sort((a,b)=>a-b),pairs=[];for(let i=0;i<labels.length;i++)for(let j=i+1;j<labels.length;j++)pairs.push([labels[i],labels[j]]);
 const inv=o=>pairs.reduce((m,[a,b],i)=>o.indexOf(a)>o.indexOf(b)?m|1n<<BigInt(i):m,0n);
 const masks=g.map(x=>inv(x.o)),ix=new Map(g.map((x,i)=>[x.o.join(','),i])),all=[];
 function perms(a,p=[]){if(!a.length){all.push({o:p,mask:inv(p),i:ix.get(p.join(','))});return;}a.forEach((x,i)=>perms(a.filter((_,j)=>j!==i),p.concat(x)));}
 perms(labels);
 let calls=0,capHit=false,answer=null,cache=new Set();
 function visit(R,F){
  if(answer||capHit)return;let key=[...R].sort((a,b)=>a-b).join(',')+'|'+F.toString();if(cache.has(key))return;cache.add(key);if(++calls>cap){capHit=true;return;}
  if([...R].some(i=>masks[i]&F))return;
  let banned=masks.flatMap((x,i)=>x&F?[i]:[]),min=minConstrainedClosure(g,lam,[...R],banned);if(!min||min.z>=0n)return;let chosen=new Set(min.chosen),U=min.chosen.reduce((a,i)=>a|masks[i],0n);
  let bad=all.find(x=>(x.mask&~U)===0n&&(x.i===undefined||!chosen.has(x.i)));
  if(!bad){answer={chosen:min.chosen,z:min.z.toString(),inversions:U.toString()};return;}
  if(bad.i!==undefined)visit(new Set([...R,bad.i]),F);for(let i=0;i<pairs.length;i++)if(bad.mask>>BigInt(i)&1n)visit(R,F|1n<<BigInt(i));
 }
 visit(new Set(),0n);return {status:answer?'negative':capHit?'cap':'proved',calls,answer};
}
function treeOracle(P,D,G,lam){
 const ix=new Map(G.map((g,i)=>[g[0].o.slice().sort((a,b)=>a-b).join(','),i])),nodes=G.map((g,i)=>({g,i,labels:g[0].o.slice().sort((a,b)=>a-b),children:[]}));
 const root=[];for(let n of nodes){let a=0;while(n.labels.includes(a))a++;if(a===n.labels.length){root.push(n);continue;}let b=n.labels.at(-1),par=n.labels.filter(x=>x!==b).concat(a).sort((x,y)=>x-y),p=ix.get(par.join(','));
 // All present ideals have a present parent. Missing from the candidate universe => impossible.
 if(p===undefined)continue;
 let cross=P.cross.filter(([i,t])=>t===a).length,more=n.labels.filter(x=>x>a).length;
 n.R=D+1-cross-more;if(n.R<1)continue;nodes[p].children.push(n);
 }
 function solve(n){
  let g=n.g,j=g.findIndex(x=>x.o.every((t,i)=>!i||x.o[i-1]<t));if(j<0)return null;
  let c=minConstrainedClosure(g,lam,[j]);if(!c)return null;
  let v=g[0].v.map((_,k)=>c.chosen.reduce((s,i)=>s+g[i].v[k],0n)),E=c.chosen.reduce((s,i)=>s+g[i].E,0n),z=c.z;
  let rows=[[n.i,1n,c.chosen]];
  for(let ch of n.children){let q=solve(ch);if(q&&q.z<0n){let R=BigInt(ch.R);z+=R*q.z;E+=R*q.E;v=v.map((x,i)=>x+R*q.v[i]);for(let [i,r,c]of q.rows)rows.push([i,R*r,c]);}}
  assert(z===lam.reduce((s,[i,r])=>s+r*v[i],0n),'tree exact');return {z,v,E,rows};
 }
 return root.map(solve).filter(x=>x);
}
function treeStronger(P,D,stats){
 const G=groupDownsets(P,D),cols=[];stats.treeCalls=(stats.treeCalls||0)+1;stats.treeTypes=(stats.treeTypes||0)+G.reduce((s,g)=>s+g.length,0);
 for(let g of G)if(g[0].o.slice().sort((a,b)=>a-b).every((t,i)=>t===i)){let j=g.findIndex(x=>x.o.every((t,i)=>!i||x.o[i-1]<t));if(j>=0){let c=minConstrainedClosure(g,[[0,0n]],[j]);if(c){cols.push({E:c.chosen.reduce((a,i)=>a+g[i].E,0n),v:g[0].v.map((_,k)=>c.chosen.reduce((a,i)=>a+g[i].v[k],0n))});}}}
 if(!cols.length)return [];
 for(let k=0;k<40;k++){let L=findDual(cols,stats);if(!L)return null;let cuts=treeOracle(P,D,G,L).filter(x=>x.z<0n);if(!cuts.length)return L;cols.push(...cuts);}
 return null;
}

function independentMinimum(g,lam,root){
 const n=g.length,S=n,T=n+1,A=Array.from({length:n+2},()=>Array(n+2).fill(0n));
 const score=g.map(x=>lam.reduce((q,[i,v])=>q+x.v[i]*v,0n)), sum=score.reduce((q,x)=>q+(x<0n?-x:0n),0n),INF=score.reduce((q,x)=>q+(x<0n?-x:x),1n);
 for(let i=0;i<n;i++){if(score[i]<0n)A[S][i]+=-score[i];else A[i][T]+=score[i];for(let j of g[i].down)A[i][j]+=INF;if(g[i].impossible)A[i][T]+=INF;}A[S][root]+=INF;
 let f=0n;while(true){let prev=Array(n+2).fill(-1),q=[S];prev[S]=S;for(let u of q){for(let v=0;v<n+2;v++)if(A[u][v]>0n&&prev[v]<0){prev[v]=u;q.push(v);}if(prev[T]>=0)break;}if(prev[T]<0)break;let d=INF;for(let v=T;v!==S;v=prev[v])if(A[prev[v]][v]<d)d=A[prev[v]][v];for(let v=T;v!==S;v=prev[v]){A[prev[v]][v]-=d;A[v][prev[v]]+=d;}f+=d;}
 return f>=INF?null:f-sum;
}
function verifyIndependent(P,D,G,lam){
 let results=new Map(),graph=new Map(),rows=0;for(let g of G){let labels=g[0].o.slice().sort((a,b)=>a-b),key=labels.join(','),j=g.findIndex(x=>x.o.join(',')===key);if(j<0)continue;
 let v=independentMinimum(g,lam,j),primary=minConstrainedClosure(g,lam,[j]);assert(v===(primary?.z??null),'independent minimum');if(v===null)continue;rows+=g.length;
 graph.set(key,{labels,own:v,children:[]});}
 for(let [key,o]of graph){let a=0;while(o.labels.includes(a))a++;if(a===o.labels.length){o.root=true;continue;}let b=o.labels.at(-1),par=o.labels.filter(x=>x!==b).concat(a).sort((a,b)=>a-b).join(','),p=graph.get(par);if(!p)continue;let R=D+1-P.cross.filter(([_,t])=>t===a).length-o.labels.filter(t=>t>a).length;if(R>=1)p.children.push([key,BigInt(R)]);}
 function f(key){if(results.has(key))return results.get(key);let o=graph.get(key),v=o.own;for(let [k,R]of o.children){let z=f(k);if(z<0n)v+=z*R;}results.set(key,v);return v;}
 let roots=[...graph].filter(([k,o])=>o.root).map(([k])=>f(k));return {rows,groups:graph.size,roots};
}

const cases=[
  {
    "D": 4,
    "w": [
      15
    ],
    "L": [
      [
        0,
        "626"
      ],
      [
        1,
        "14"
      ],
      [
        4,
        "82"
      ],
      [
        5,
        "6"
      ],
      [
        6,
        "35"
      ],
      [
        8,
        "22"
      ],
      [
        9,
        "9"
      ],
      [
        11,
        "22"
      ],
      [
        12,
        "46"
      ],
      [
        13,
        "55"
      ],
      [
        15,
        "1"
      ],
      [
        16,
        "14"
      ],
      [
        17,
        "20"
      ],
      [
        18,
        "37"
      ],
      [
        22,
        "2"
      ],
      [
        23,
        "2"
      ],
      [
        24,
        "5"
      ]
    ]
  },
  {
    "D": 4,
    "w": [
      23
    ],
    "L": [
      [
        0,
        "55"
      ],
      [
        1,
        "3"
      ],
      [
        4,
        "13"
      ],
      [
        5,
        "3"
      ],
      [
        6,
        "8"
      ],
      [
        8,
        "5"
      ],
      [
        9,
        "8"
      ],
      [
        17,
        "1"
      ],
      [
        18,
        "4"
      ],
      [
        23,
        "1"
      ]
    ]
  },
  {
    "D": 4,
    "w": [
      53
    ],
    "L": [
      [
        0,
        "50"
      ],
      [
        4,
        "23"
      ],
      [
        6,
        "15"
      ],
      [
        9,
        "9"
      ],
      [
        13,
        "1"
      ],
      [
        24,
        "1"
      ]
    ]
  },
  {
    "D": 5,
    "w": [
      229
    ],
    "L": [
      [
        0,
        "46"
      ],
      [
        5,
        "23"
      ],
      [
        7,
        "17"
      ],
      [
        10,
        "7"
      ],
      [
        13,
        "4"
      ],
      [
        14,
        "1"
      ],
      [
        40,
        "1"
      ]
    ]
  },
  {
    "D": 5,
    "w": [
      233
    ],
    "L": [
      [
        0,
        "564"
      ],
      [
        5,
        "263"
      ],
      [
        9,
        "2"
      ],
      [
        10,
        "93"
      ],
      [
        14,
        "55"
      ],
      [
        18,
        "1"
      ],
      [
        19,
        "6"
      ],
      [
        39,
        "5"
      ],
      [
        40,
        "5"
      ],
      [
        44,
        "1"
      ],
      [
        47,
        "1"
      ],
      [
        48,
        "1"
      ],
      [
        49,
        "1"
      ]
    ]
  },
  {
    "D": 5,
    "w": [
      357
    ],
    "L": [
      [
        0,
        "49"
      ],
      [
        5,
        "25"
      ],
      [
        7,
        "16"
      ],
      [
        10,
        "6"
      ],
      [
        13,
        "3"
      ],
      [
        14,
        "1"
      ],
      [
        32,
        "1"
      ]
    ]
  },
  {
    "D": 5,
    "w": [
      421
    ],
    "L": [
      [
        0,
        "461"
      ],
      [
        5,
        "223"
      ],
      [
        7,
        "171"
      ],
      [
        8,
        "1"
      ],
      [
        10,
        "87"
      ],
      [
        13,
        "20"
      ],
      [
        14,
        "21"
      ],
      [
        23,
        "8"
      ],
      [
        25,
        "7"
      ]
    ]
  },
  {
    "D": 5,
    "w": [
      453
    ],
    "L": [
      [
        0,
        "470"
      ],
      [
        5,
        "238"
      ],
      [
        7,
        "158"
      ],
      [
        10,
        "87"
      ],
      [
        13,
        "12"
      ],
      [
        14,
        "20"
      ],
      [
        17,
        "1"
      ],
      [
        18,
        "14"
      ],
      [
        19,
        "2"
      ]
    ]
  }
];
function verifyCases(){return cases.map(({D,w,L})=>{let P=prefixData(w,2*D-1),G=groupDownsets(P,D),lam=L.map(([i,v])=>[i,BigInt(v)]),a=treeOracle(P,D,G,lam),b=verifyIndependent(P,D,G,lam);assert(a.length===b.roots.length&&a.every((x,i)=>x.z===b.roots[i]&&x.z>=0n),'root replay');return {D,w,...b};});}
function ratioAudit(){
let checks=0,strict=0,eq=0,instances=0,seed=9871;const rand=()=>((seed=Math.imul(1664525,seed)+1013904223|0)>>>0)/2**32;
for(let n=2;n<=12;n++)for(let rep=0;rep<120;rep++){
 let pred=Array(n).fill(0);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rand()<.15+rep%5*.12)pred[j]|=(1<<i)|pred[i];
 let full=(1<<n)-1,deg=Array(n).fill(0).map((_,i)=>Array.from({length:n},(_,j)=>j!==i&&!(pred[j]>>i&1)&&!(pred[i]>>j&1)).filter(Boolean).length),D=Math.max(...deg),memo=new Map([[full,1n]]);
 function E(I){if(memo.has(I))return memo.get(I);let z=0n;for(let j=0;j<n;j++)if(!(I>>j&1)&&!(pred[j]&~I))z+=E(I|1<<j);memo.set(I,z);return z;}
 E(0);instances++;
 for(let I of memo.keys())if(I!==full&&I){let a=0;while(I>>a&1)a++;let b=31-Math.clz32(I);if(a>b)continue;let J=(I^(1<<b))|(1<<a),more=0;for(let j=a+1;j<n;j++)if(I>>j&1)more++;
 let R=D+1-more,exactR=deg[a]+1-more;
 if(!memo.has(J)||R<1||E(I)>BigInt(exactR)*E(J)||E(I)>BigInt(R)*E(J))throw Error('bound');
 checks++;if(E(I)===BigInt(exactR)*E(J))eq++;if(exactR<R)strict++;
 }
}
return {instances,checks,strict,eq};
}
function fullAudit(){
let checked=0,groups=0,orders=0,seed=31877;
const rng=()=>((seed=Math.imul(1664525,seed)+1013904223|0)>>>0)/2**32;
for(let n=4;n<=10;n++)for(let rep=0;rep<40;rep++){
 let pred=Array(n).fill(0);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(rng()<.4+rep%3*.14)pred[j]|=(1<<i)|pred[i];
 let full=(1<<n)-1,deg=Array(n).fill(0).map((_,i)=>range(n).filter(j=>i!==j&&!(pred[j]>>i&1)&&!(pred[i]>>j&1)).length),D=Math.max(...deg);if(D===0||D>5)continue;
 let b=2*D-1; // distance cap holds in any natural order? for incomparable i<j, every intermediate incomparable with i or j.
 let w=range(n).map(i=>range(Math.min(b,n-i-1)).reduce((s,k)=>s+((pred[i+k+1]>>i&1)?0:1<<k),0));
 for(let m=1;m<n;m++){
  let P=prefixData(w.slice(0,m),b),G=groupDownsets(P,D),ix=new Map(G.map((g,i)=>[g[0].o.slice().sort((a,b)=>a-b).join(','),i])),actual=new Map(),tail=(full^((1<<m)-1)),k=Math.min(D,n-m),memo=new Map([[tail,1n]]);
  function E(I){if(memo.has(I))return memo.get(I);let z=0n;for(let j=m;j<n;j++)if(!(I>>j&1)&&!(pred[j]&tail&~I))z+=E(I|1<<j);memo.set(I,z);return z;}
  function walk(I,o){if(o.length===k){let key=o.slice().sort((a,b)=>a-b).join(','),i=ix.get(key);assert(i!==undefined,'actual group missing');let g=G[i],j=g.findIndex(x=>x.o.join(',')===o.join(','));assert(j>=0,'actual order missing');if(!actual.has(i))actual.set(i,{J:new Set(),W:E(I),I});actual.get(i).J.add(j);return;}for(let j=m;j<n;j++)if(!(I>>j&1)&&!(pred[j]&tail&~I))walk(I|1<<j,o.concat(j-m));}
  walk(0,[]);
  let lam=range(G[0][0].v.length).map(i=>[i,BigInt(Math.floor(rng()*4))]);let z=0n,W0=0n;
  for(let [i,a]of actual){groups++;orders+=a.J.size;let g=G[i];assert([...a.J].every(j=>!g[j].impossible&&g[j].down.every(t=>a.J.has(t))),'actual closure');let labels=g[0].o.slice().sort((a,b)=>a-b),missing=0;while(labels.includes(missing))missing++;if(missing===labels.length)W0=a.W;
   else{let last=labels.at(-1),pkey=labels.filter(t=>t!==last).concat(missing).sort((a,b)=>a-b).join(','),par=actual.get(ix.get(pkey)),R=D+1-P.cross.filter(([_,t])=>t===missing).length-labels.filter(t=>t>missing).length;assert(par&&R>=1&&a.W<=BigInt(R)*par.W,'actual parent ratio');}
   for(let j of a.J)z+=a.W*lam.reduce((v,[l,r])=>v+r*g[j].v[l],0n);
  }
  let oracle=treeOracle(P,D,G,lam),root=oracle.find(x=>x.rows[0]&&G[x.rows[0][0]][0].o.length===k);assert(root&&W0>0n&&z>=root.z*W0,'actual weighted bound');
  checked++;
 }
}
return {checked,groups,orders};
}
console.log(JSON.stringify({certificates:verifyCases(),ratio:ratioAudit(),prefix:fullAudit()},(_,v)=>typeof v==='bigint'?v.toString():v,2));
