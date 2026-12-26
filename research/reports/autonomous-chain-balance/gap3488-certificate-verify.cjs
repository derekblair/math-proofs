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
 return {E,C,X,T,v:[...C,...X,...T].map(x=>1250n*x-436n*E)};
}
function verify(D,limit,cap,records){const cert=new Map(records.map(([w,l])=>[w.join(','),l]));assert(cert.size===records.length,'duplicate cert');const seen=new Set();
 const b=2*D-1,alphabet=range(1<<b).filter(x=>pc(x)<=D);let halt=false,stats={D,visited:0,terminal:0,invalid:0,pruned:0,single:0,two:0,multi:0,tailColumns:0,typesMax:0,exceptions:[],depth:0,unresolved:0,examples:[]};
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
 function go(w){
  if(halt)return;stats.visited++;stats.depth=Math.max(stats.depth,w.length);if(stats.visited>=cap){halt=true;return;}
  let P=prefixData(w,b);
  if(!pending(w)){stats.terminal++;let s=signs(P,{r:[],o:[],req:[]});if(s.C.every(x=>3n*x<s.E)){stats.examples.push({counterexample:w,E:String(s.E)});halt=true;}else if(s.C.every(x=>1250n*x<436n*s.E)){let mx=s.C.reduce((a,b)=>a>b?a:b,0n);stats.exceptions.push({w,E:String(s.E),max:String(mx)});}return;}
  let forced=prop(w);if(!forced){stats.invalid++;return;}
  
  const key=w.join(',');
  if(cert.has(key)){
   assert(!seen.has(key),'revisited cert');seen.add(key);let types=tailTypes(P,D),l=cert.get(key).map(([i,x])=>[i,BigInt(x)]);
   if(!l.length)assert(types.length===0,'empty cert with actual columns');
   else{
    assert(l.every(([i,x])=>Number.isInteger(i)&&i>=0&&x>0n),'nonnegative witness');
    for(let t of types){const v=signs(P,t).v;assert(l.every(([i])=>i<v.length),'index');assert(l.reduce((s,[i,x])=>s+x*v[i],0n)>=0n,'certificate failed');stats.tailColumns++;}
   }
   stats.pruned++;return;
  }
  if(w.length>=limit){stats.unresolved++;if(stats.examples.length<3)stats.examples.push(w);return;}
  for(let c of alphabet){if(forced.every((z,i)=>z<0||z===(c>>i&1))&&valid(w,c))go(w.concat(c));if(halt)return;}
 }
 for(let c of alphabet)if(c)go([c]);assert(seen.size===cert.size,'unused cert');assert(!halt&&!stats.unresolved,'proof incomplete');return {...stats,halt,proved:true,certificates:seen.size};
}

const CERT=[require('./gap3488-certificate-1.json'),require('./gap3488-certificate-2.json'),require('./gap3488-certificate-3.json'),require('./gap3488-certificate-4.json'),require('./gap3488-certificate-5.json'),require('./gap3488-certificate-6.json')].flat();
console.log(JSON.stringify(verify(4,20,200000,CERT)));
