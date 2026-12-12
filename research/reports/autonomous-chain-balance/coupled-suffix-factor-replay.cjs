// Exact coupled suffix-cone certificates for bounded-incomparability posets.
const assert=(b,m)=>{if(!b)throw Error(m)},range=n=>Array.from({length:n},(_,i)=>i),pc=x=>{let c=0;while(x){x&=x-1;c++;}return c;};
function prefixData(w,b){
 const m=w.length,pr=range(m).map(()=>0),pairs=[];
 for(let j=0;j<m;j++)for(let i=0;i<j;i++)if(j-i>b||!(w[i]>>(j-i-1)&1))pr[j]|=1<<i;else pairs.push([i,j]);
 const seen=new Set([0]),st=[0];for(let I of st)for(let j=0;j<m;j++)if(!(I>>j&1)&&!(pr[j]&~I)){let J=I|1<<j;if(!seen.has(J)){seen.add(J);st.push(J);}}
 st.sort((a,b)=>a-b);const pos=new Map(st.map((v,i)=>[v,i])),tr=st.map(I=>{let z=[];for(let j=0;j<m;j++)if(!(I>>j&1)&&!(pr[j]&~I))z.push({next:pos.get(I|1<<j),j,inv:pairs.flatMap(([i,k],p)=>k===j&&!(I>>i&1)?[p]:[])});return z;});
 return {w,b,m,pr,pairs,st,tr};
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
 function add(){const r=seq.map(t=>req[t]);list.set(r.join(','),r);}
 function rec(used){
  const k=seq.length;if(k===D){add();return;}
  if(k>=need&&used===(1<<k)-1)add(); // possible short completion ending here
  let canStop=false;
  for(let t=0;t<=Math.min(L-1,k+D);t++)if(!(used>>t&1)&&req[t]===all){
   trial(t,used,()=>{canStop=true;});if(canStop)break;
  }
  if(canStop)add();
  for(let t=0;t<=Math.min(L-1,k+D);t++)if(!(used>>t&1)&&req[t]!==all)trial(t,used,()=>{seq.push(t);rec(used|1<<t);seq.pop();});
 }
 rec(0);return [...list.values()];
}
function signs(P,req){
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
 return {E,C,v:C.map(x=>3n*x-E)};
}

// Each feasible future ideal T has a common suffix count for all its linear orders;
// relax to every possible induced order on T consistent with known prefix relations.
function groupedTypes(P,D,stats){
 const {w,b,m}=P,L=2*D,all=(1<<m)-1,req=range(L).map(t=>{let z=0;for(let i=0;i<m;i++){let d=m+t-i;if(d>b||!(w[i]>>(d-1)&1))z|=1<<i;}return z;});
 let need=0;for(let t=0;t<L;t++)if(req[t]!==all)need=t+1;
 const baseAdj=range(L).map(()=>0),baseDeg=req.map(x=>m-pc(x));
 for(let j=0;j<L;j++)for(let i=0;i<j;i++)if(req[i]&~req[j]){baseAdj[i]|=1<<j;baseAdj[j]|=1<<i;baseDeg[i]++;baseDeg[j]++;}
 if(baseDeg.some(x=>x>D))return [];
 const cache=new Map,columns=new Map;
 function get(seq){let a=[];for(let t of seq){if(req[t]===all)break;a.push(req[t]);}let key=a.join(',');if(!cache.has(key)){cache.set(key,signs(P,a));stats.groupSign++;}return cache.get(key);}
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
   const pr=new Map(A.map(j=>[j,A.reduce((s,i)=>i<j&&!(adj[i]>>j&1)?s|1<<i:s,0)]));let E=0n,C=P.pairs.map(()=>0n),seq=[];
   function le(I){
    if(I===T){const x=get(seq);E+=x.E;for(let j=0;j<C.length;j++)C[j]+=x.C[j];return;}
    for(let j of A)if(!(I>>j&1)&&!(pr.get(j)&~I)){seq.push(j);le(I|1<<j);seq.pop();}
   }
   le(0);assert(E>0n,'group LE');const v=C.map(x=>3n*x-E);stats.groupOrders++;
   // A uniform rational column is a point in normalized reversal excess space.
   // Exact gcd normalization deduplicates proportional columns.
   const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){let r=a%b;a=b;b=r;}return a;};let g=E;for(let x of v)g=gcd(g,x);
   const key=[E/g,...v.map(x=>x/g)].join(',');if(!columns.has(key))columns.set(key,{E:E/g,v:v.map(x=>x/g)});
  }
  enumOrders(0);
 }
 for(let h=need;h<D;h++)handle((1<<h)-1); // short completion includes all tail vertices.
 for(let T=0;T<1<<L;T++)if(pc(T)===D)handle(T);
 return [...columns.values()];
}

let seed=57438;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32;};
function prandom(n,b){const pr=range(n).map(()=>0);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(j-i>b||rnd()<0.3)pr[j]|=1<<i|pr[i];return pr;}
function rangeDegree(pr){let n=pr.length,d=range(n).map(()=>0);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(!(pr[j]>>i&1)){d[i]++;d[j]++;}return Math.max(0,...d);}
function word(pr,b){return pr.map((_,i)=>{let w=0;for(let j=i+1;j<pr.length;j++)if(!(pr[j]>>i&1)){assert(j-i<=b,'bandwidth');w|=1<<(j-i-1);}return w;});}
function literal(pr){
 const n=pr.length,E={count:0n,c:range(n).map(()=>range(n).map(()=>0n))},all=(1<<n)-1;
 function dfs(I,L){if(I===all){E.count++;for(let k=0;k<n;k++)for(let j=k+1;j<n;j++)if(L[k]>L[j])E.c[L[j]][L[k]]++;return;}
 for(let j=0;j<n;j++)if(!(I>>j&1)&&!(pr[j]&~I))dfs(I|1<<j,L.concat(j));}dfs(0,[]);return E;
}
function check(pr,stats,literalCheck){
 const n=pr.length,D=Math.max(1,rangeDegree(pr)),b=2*D-1;if(b>28||n>25)return;const w=word(pr,b),full=prefixData(w,b),truth=signs(full,[]);
 if(literalCheck){const z=literal(pr);assert(z.count===truth.E,'literal count');for(let i=0;i<full.pairs.length;i++){let [a,b]=full.pairs[i];assert(z.c[a][b]===truth.C[i],'literal inversion');stats.literalPairs++;}}
 for(let m=1;m<n;m++){
  const P=prefixData(w.slice(0,m),b),k=n-m,tail=pr.slice(m).map(x=>x>>>m),all=(1<<k)-1,cache=new Map,types=new Map,group=new Map,req=range(k).map(t=>pr[m+t]&((1<<m)-1));
  const key0=seq=>{let a=[];for(let t of seq){if(req[t]===(1<<m)-1)break;a.push(req[t]);}return a.join(',');};
  function e(I){if(I===all)return 1n;if(cache.has(I))return cache.get(I);let z=0n;for(let t=0;t<k;t++)if(!(I>>t&1)&&!(tail[t]&~I))z+=e(I|1<<t);cache.set(I,z);return z;}
  function rec(I,seq){
   if(seq.length===Math.min(D,k)){const K=key0(seq),z=e(I);types.set(K,(types.get(K)||0n)+z);if(!group.has(I))group.set(I,new Map);let G=group.get(I);G.set(K,(G.get(K)||0n)+1n);return;}
   for(let t=0;t<k;t++)if(!(I>>t&1)&&!(tail[t]&~I))rec(I|1<<t,seq.concat(t));
  }rec(0,[]);assert([...types.values()].reduce((a,b)=>a+b,0n)===e(0),'tail weights');
  let C=P.pairs.map(()=>0n),Z=0n;
  const relaxed=new Set(tailTypes(P,D).map(r=>r.join(',')));
  for(let [key,z]of types){assert(relaxed.has(key),'actual type absent');const r=key?key.split(',').map(Number):[],s=signs(P,r);Z+=z*s.E;for(let i=0;i<C.length;i++)C[i]+=z*s.C[i];stats.actualTypes++;}
  assert(Z===truth.E,'factor total');for(let i=0;i<P.pairs.length;i++){let [a,b]=P.pairs[i],j=full.pairs.findIndex(([x,y])=>x===a&&y===b);assert(C[i]===truth.C[j],'factor inverse');stats.factorPairs++;}
  if(D<=4&&m<=10&&P.pairs.length){
   const q={groupSign:0,groupOrders:0},cols=groupedTypes(P,D,q);stats.groupOrders+=q.groupOrders;stats.groupTypes+=cols.length;
   for(let [T,G]of group){let E=0n,C=P.pairs.map(()=>0n);for(let [key,z]of G){const r=key?key.split(',').map(Number):[],s=signs(P,r);E+=z*s.E;for(let i=0;i<C.length;i++)C[i]+=z*s.C[i];}
    let v=C.map(x=>3n*x-E);assert(cols.some(c=>c.v.every((x,i)=>x*E===v[i]*c.E)),'missing group');stats.actualGroups++;}
  }
  stats.cuts++;
 }
}
const stats={fixtures:0,cuts:0,literalPairs:0,factorPairs:0,actualTypes:0,groupOrders:0,groupTypes:0,actualGroups:0};
for(let n=2;n<=14;n++)for(let trial=0;trial<12;trial++){let pr=prandom(n,1+trial%4);if(rangeDegree(pr)>6)continue;check(pr,stats,n<=9);stats.fixtures++;}
console.log(JSON.stringify(stats));