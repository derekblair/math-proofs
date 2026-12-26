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
let seed=57438;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32;};
function prandom(n,b){const pr=range(n).map(()=>0);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(j-i>b||rnd()<0.3)pr[j]|=1<<i|pr[i];return pr;}
function degree(pr){let n=pr.length,d=range(n).map(()=>0);for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(!(pr[j]>>i&1)){d[i]++;d[j]++;}return Math.max(0,...d);}
function word(pr,b){return pr.map((_,i)=>{let w=0;for(let j=i+1;j<pr.length;j++)if(!(pr[j]>>i&1)){assert(j-i<=b,'bandwidth');w|=1<<(j-i-1);}return w;});}
let stats={fixtures:0,cuts:0,types:0,exactInside:0,exactCross:0,lowerTail:0,strictTailError:0};
for(let n=2;n<=14;n++)for(let trial=0;trial<12;trial++){
 const pr=prandom(n,1+trial%4),D=Math.max(1,degree(pr));if(D>6)continue;stats.fixtures++;const b=2*D-1,w=word(pr,b),P0=prefixData(w,b),truth=signs(P0,{r:[],o:[],req:[]}),pair=new Map(P0.pairs.map(([i,j],k)=>[i+','+j,truth.C[k]]));
 for(let m=1;m<n;m++){
  const P=prefixData(w.slice(0,m),b),k=n-m,tail=pr.slice(m).map(x=>x>>>m),all=(1<<k)-1,cache=new Map,types=new Map,req=range(k).map(t=>pr[m+t]&((1<<m)-1));
  const key=t=>t.o.join(',')+'|'+t.r.length;
  function e(I){if(I===all)return 1n;if(cache.has(I))return cache.get(I);let z=0n;for(let t=0;t<k;t++)if(!(I>>t&1)&&!(tail[t]&~I))z+=e(I|1<<t);cache.set(I,z);return z;}
  function rec(I,seq){
   if(seq.length===Math.min(D,k)){let r=[],stop=-1;for(let t of seq){if(req[t]===(1<<m)-1){stop=t;break;}r.push(t);}let t={r,o:stop<0?r:r.concat(stop),req:r.map(t=>req[t])},z=e(I),K=key(t);types.set(K,{t,z:(types.get(K)?.z??0n)+z});return;}
   for(let t=0;t<k;t++)if(!(I>>t&1)&&!(tail[t]&~I))rec(I|1<<t,seq.concat(t));
  }rec(0,[]);
  let Z=0n,C=P.pairs.map(()=>0n),X=P.cross.map(()=>0n),T=P.tails.map(()=>0n),relaxed=new Set(tailTypes(P,D).map(key));
  for(let {t,z} of types.values()){assert(relaxed.has(key(t)),'type absent');const s=signs(P,t);Z+=z*s.E;for(let i=0;i<C.length;i++)C[i]+=z*s.C[i];for(let i=0;i<X.length;i++)X[i]+=z*s.X[i];for(let i=0;i<T.length;i++)T[i]+=z*s.T[i];stats.types++;}
  assert(Z===truth.E,'count');P.pairs.forEach(([i,j],k)=>{assert(C[k]===(pair.get(i+','+j)??0n),'inside');stats.exactInside++});
  P.cross.forEach(([i,t],k)=>{assert(X[k]===(pair.get(i+','+(m+t))??0n),'cross');stats.exactCross++});
  P.tails.forEach(([s,t],k)=>{const a=pair.get((m+s)+','+(m+t))??0n;assert(T[k]<=a,'lower-tail');if(T[k]<a)stats.strictTailError++;stats.lowerTail++});
  stats.cuts++;
 }
}
console.log(JSON.stringify(stats));