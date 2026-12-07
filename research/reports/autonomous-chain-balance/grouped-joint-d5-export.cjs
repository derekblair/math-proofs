// Exact coupled suffix-cone certificates for bounded-incomparability posets.
const assert=(b,m)=>{if(!b)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i),pc=x=>{let c=0;while(x){x&=x-1;c++;}return c;};
function prefixData(w,b,H=(b+1)/2){
 const m=w.length,pr=range(m).map(()=>0),pairs=[];
 for(let j=0;j<m;j++)for(let i=0;i<j;i++)if(j-i>b||!(w[i]>>(j-i-1)&1))pr[j]|=1<<i;else pairs.push([i,j]);
 const seen=new Set([0]),st=[0];for(let I of st)for(let j=0;j<m;j++)if(!(I>>j&1)&&!(pr[j]&~I)){let J=I|1<<j;if(!seen.has(J)){seen.add(J);st.push(J);}}
 st.sort((a,b)=>a-b);const pos=new Map(st.map((v,i)=>[v,i])),tr=st.map(I=>{let z=[];for(let j=0;j<m;j++)if(!(I>>j&1)&&!(pr[j]&~I))z.push({next:pos.get(I|1<<j),j,inv:pairs.flatMap(([i,k],p)=>k===j&&!(I>>i&1)?[p]:[])});return z;});
 const D=(b+1)/2,L=D+H,cross=[];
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
function groupedTypes(P,D,stats,H=D){
 const {w,b,m}=P,L=D+H,all=(1<<m)-1,req=range(L).map(t=>{let z=0;for(let i=0;i<m;i++){let d=m+t-i;if(d>b||!(w[i]>>(d-1)&1))z|=1<<i;}return z;});
 let need=0;for(let t=0;t<L;t++)if(req[t]!==all)need=t+1;
 const baseAdj=range(L).map(()=>0),baseDeg=req.map(x=>m-pc(x));
 for(let j=0;j<L;j++)for(let i=0;i<j;i++)if(req[i]&~req[j]){baseAdj[i]|=1<<j;baseAdj[j]|=1<<i;baseDeg[i]++;baseDeg[j]++;}
 if(baseDeg.some(x=>x>D))return [];
 const cache=new Map,columns=new Map;
 function get(seq){let r=[];for(let t of seq){if(req[t]===all||r.length===D)break;r.push(t);}let key=seq.join(',');if(!cache.has(key)){cache.set(key,signs(P,{r,o:seq.slice(),req:r.map(t=>req[t])}));stats.groupSign++;}return cache.get(key);}
 function handle(T){
  let h=pc(T),A=range(L).filter(i=>T>>i&1),deg=baseDeg.slice(),adj=baseAdj.slice(),bad=false;
  function add(i,j){if(adj[i]>>j&1)return true;adj[i]|=1<<j;adj[j]|=1<<i;deg[i]++;deg[j]++;return deg[i]<=D&&deg[j]<=D;}
  function rem(i,j){adj[i]^=1<<j;adj[j]^=1<<i;deg[i]--;deg[j]--;}
  // T ideal => each earlier omitted tail label incomparable with each selected later one.
  for(let j of A)for(let i=0;i<j;i++)if(!(T>>i&1)&&!add(i,j))bad=true;
  if(bad)return;
  const unknown=[];for(let j of A)for(let i of A)if(i<j&&!(adj[i]>>j&1))unknown.push([i,j]);
  function enumOrders(k){
   if(k<unknown.length){const [i,j]=unknown[k];enumOrders(k+1);if(deg[i]<D&&deg[j]<D){add(i,j);enumOrders(k+1);rem(i,j);}return;}
   // Transitivity within T, and all mandatory prefix-driven incomparabilities.
   for(let i of A)for(let j of A)if(i<j&&!(adj[i]>>j&1))for(let k of A)if(j<k&&!(adj[j]>>k&1)&&(adj[i]>>k&1))return;
   // Joint-poset ideal DP: all orderings of T are counted at once.
   const n=m+A.length,prs=P.pr.slice(),at=new Map(A.map((t,i)=>[t,m+i]));
   for(const j of A){
    let q=req[j];for(const i of A)if(i<j&&!(adj[i]>>j&1))q|=1<<at.get(i);prs.push(q);
   }
   const rows=[...P.pairs,...P.cross.map(([i,t])=>at.has(t)?[i,at.get(t)]:null),...P.tails.map(([s,t])=>at.has(t)?at.has(s)?[at.get(s),at.get(t)]:'always':null)];
   const seen=new Set([0]),ides=[0],full=(1<<n)-1;
   for(let I of ides)for(let j=0;j<n;j++)if(!(I>>j&1)&&!(prs[j]&~I)){let J=I|1<<j;if(!seen.has(J)){seen.add(J);ides.push(J);}}
   ides.sort((a,b)=>a-b);
   const F=new Map([[0,1n]]),B=new Map([[full,1n]]);
   for(const I of ides){let f=F.get(I)||0n;for(let j=0;j<n;j++)if(!(I>>j&1)&&!(prs[j]&~I)){let J=I|1<<j;F.set(J,(F.get(J)||0n)+f);}}
   const E=F.get(full);assert(E>0n,'joint LE');let C=rows.map(r=>r==='always'?E:0n);
   const by=range(n).map(()=>[]);rows.forEach((r,k)=>{if(Array.isArray(r))by[r[1]].push([r[0],k]);});
   for(let ix=ides.length-2;ix>=0;ix--){
    const I=ides[ix];let q=0n;
    for(let j=0;j<n;j++)if(!(I>>j&1)&&!(prs[j]&~I)){
     let J=I|1<<j,z=B.get(J)||0n;q+=z;
     if(by[j].length){let f=F.get(I)*z;for(let [i,k] of by[j])if(!(I>>i&1))C[k]+=f;}
    }
    B.set(I,q);
   }
   assert(B.get(0)===E,'joint counts');const v=C.map(x=>3n*x-E);stats.groupOrders++;
   // A uniform rational column is a point in normalized reversal excess space.
   // Exact gcd normalization deduplicates proportional columns.
   const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){let r=a%b;a=b;b=r;}return a;};let g=E;for(let x of v)g=gcd(g,x);
   const key=[E/g,...v.map(x=>x/g)].join(',');if(!columns.has(key))columns.set(key,{E:E/g,v:v.map(x=>x/g)});
  }
  enumOrders(0);
 }
 for(let h=need;h<H;h++)handle((1<<h)-1); // short completion includes all tail vertices.
 for(let T=0;T<1<<L;T++)if(pc(T)===H)handle(T);
 return [...columns.values()];
}

let certificate=null;
function separator(cols,pairs,stats){
 certificate=null;
 if(!cols.length){certificate=[];return true;}
 const n=cols[0].v.length;
 if(cols.some(c=>c.v.every(v=>v<0n)))return false;
 for(let i=0;i<n;i++)if(cols.every(c=>c.v[i]>=0n)){stats.single++;certificate=[[i,'1']];return true;}
 const full=(1n<<BigInt(cols.length))-1n,cover=range(n).map(i=>cols.reduce((s,c,j)=>c.v[i]>=0n?s|1n<<BigInt(j):s,0n));
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
  if((cover[i]|cover[j])!==full)continue;
  let loN=0n,loD=1n,hiN=null,hiD=1n,ok=true;
  for(const {v} of cols){const a=v[i],b=v[j];if(a===0n){if(b<0n){ok=false;break;}}
   else if(a>0n){if(-b*loD>loN*a){loN=-b;loD=a;}}
   else{if(b<0n){ok=false;break;}if(hiN===null||b*hiD<hiN*(-a)){hiN=b;hiD=-a;}}
   if(hiN!==null&&loN*hiD>hiN*loD){ok=false;break;}
  }
  if(ok){assert(cols.every(c=>loN*c.v[i]+loD*c.v[j]>=0n),'dual');stats.two++;certificate=[[i,String(loN)],[j,String(loD)]].filter(x=>x[1]!=='0');return true;}
 }
 // Numerical multiplicative weights proposes a rational certificate; only exact check prunes.
 const norm=cols.map(c=>c.v.map(x=>Number(x)/Number(c.E)));
 const w=Array(n).fill(1),sum=Array(n).fill(0);let rounds=128;
 for(let t=0;t<rounds;t++){
  const Z=w.reduce((a,b)=>a+b,0);let p=w.map(x=>x/Z);p.forEach((x,i)=>sum[i]+=x);
  let worst=0,min=Infinity;for(let j=0;j<norm.length;j++){let s=0;for(let i=0;i<n;i++)s+=p[i]*norm[j][i];if(s<min){worst=j;min=s;}}
  if(min>=-1e-8||t===rounds-1||t%32===31){
   for(let S of [10,100,1000,10000,1000000,100000000]){
    for(let pp of [p,sum.map(x=>x/(t+1))]){const a=pp.map(x=>BigInt(Math.round(x*S)));if(a.some(x=>x>0n)&&cols.every(c=>c.v.reduce((s,v,i)=>s+v*a[i],0n)>=0n)){stats.multi++;certificate=a.flatMap((x,i)=>x>0n?[[i,String(x)]]:[]);return true;}}
   }
  }
  const r=norm[worst];for(let i=0;i<n;i++)w[i]*=Math.exp(0.2*r[i]);
  if(t%32===31){const M=Math.max(...w);for(let i=0;i<n;i++)w[i]/=M;}
 }
 return false;
}
const records=[];
function search(D,limit,cap){
 const b=2*D-1,alphabet=range(1<<b).filter(x=>pc(x)<=D);let halt=false,stats={D,visited:0,terminal:0,invalid:0,pruned:0,single:0,two:0,multi:0,tailColumns:0,typesMax:0,structural:0,groupInvoked:0,groupPruned:0,groupCols:0,groupSign:0,groupOrders:0,depth:0,unresolved:0,examples:[]};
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
  if(halt)return;stats.visited++;stats.depth=Math.max(stats.depth,w.length);if(stats.visited>=cap){halt=true;return;}if(stats.visited%1000===0)console.error(JSON.stringify({progress:stats.visited,D,depth:stats.depth,pruned:stats.pruned,structural:stats.structural,tailColumns:stats.tailColumns}));
  if(structural(w)){stats.structural++;return;}let P=prefixData(w,b);
  if(!pending(w)){stats.terminal++;let s=signs(P,{r:[],o:[],req:[]});if(s.C.every(x=>3n*x<s.E)){stats.examples.push({counterexample:w,E:String(s.E)});halt=true;}return;}
  let forced=prop(w);if(!forced){stats.invalid++;return;}
  if(P.pairs.length||P.cross.length){
   let types=tailTypes(P,D);stats.typesMax=Math.max(stats.typesMax,types.length);
   let cols=[];let impossible=false;for(let t of types){let s=signs(P,t);stats.tailColumns++;cols.push(s);if(s.v.every(v=>v<0n)){impossible=true;break;}}
   if(!impossible){let ids=[];if(cols.length){ids=range(cols[0].v.length).filter(i=>cols.some(c=>c.v[i]>=0n));cols=cols.map(c=>({E:c.E,v:ids.map(i=>c.v[i])}));}if(separator(cols,P.pairs,stats)){records.push([w,'O',certificate.map(([i,a])=>[ids[i],a])]);stats.pruned++;return;}}
   stats.groupInvoked++;const gc=groupedTypes(P,D,stats);stats.groupCols+=gc.length;if(separator(gc,P.pairs,stats)){records.push([w,'G',certificate]);stats.groupPruned++;stats.pruned++;return;}
   stats.deepInvoked=(stats.deepInvoked||0)+1;const Q=prefixData(w,b,D+1),hc=groupedTypes(Q,D,stats,D+1);stats.deepCols=(stats.deepCols||0)+hc.length;if(separator(hc,Q.pairs,stats)){records.push([w,'H',certificate]);stats.deepPruned=(stats.deepPruned||0)+1;stats.pruned++;return;}
  }
  if(w.length>=limit){stats.unresolved++;if(stats.examples.length<3)stats.examples.push(w);return;}
  for(let c of alphabet){if(forced.every((z,i)=>z<0||z===(c>>i&1))&&valid(w,c))go(w.concat(c));if(halt)return;}
 }
 for(let c of alphabet)if(c)go([c]);return {...stats,halt,proved:!halt&&!stats.unresolved};
}


const D=Number(process.argv[2]||5),stats=search(D,16,100000);assert(stats.proved&&stats.pruned===records.length,'closure');assert(records.every(r=>r[2].length>0),'empty cert');assert(new Set(records.map(r=>r[0].join(','))).size===records.length,'duplicate');console.error(JSON.stringify(stats));console.log(JSON.stringify({version:2,D,target:[1,3],records,stats}));

