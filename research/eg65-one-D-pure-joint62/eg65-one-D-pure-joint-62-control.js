"use strict";
"use strict";
const D=65536n;
function lb(h,e){let lo=D,hi=2n*D;while(hi-lo>1){const m=(lo+hi)>>1n;if(m**BigInt(e)<=D**BigInt(e)<<(3n*BigInt(h)))lo=m;else hi=m;}return lo;}
function f(x,y){return D**4n+x*D**3n+x*y*D**2n+x*x*y*D+x*x*y*y;}
let cores=[];
for(let p=0;p<=30;p++)for(let q=0;q<=26;q++)for(let e=0;e<=78;e++)if(Math.max(2*p,2*q,p+q+22)<=e&&e<=Math.min(3*p,3*q)){
 const x=lb(e-2*p,e),y=lb(e-2*q,e);if(BigInt(q)*D**4n>=f(x,y)&&BigInt(p)*D**4n>=f(y,x))cores.push([p,q,e]);}


const moments=cores.map(([p,q,e])=>{let h=e-2*p,s=3*q-e,S=e+3*h,W=Math.max(4*q+18*h-8*s,24*h-8*s);return [p,q,e,3*(S+W)-20*s,(q-1)*e];});
function add(A,a,b){A[a].push(b);A[b].push(a);}
function fx(n){return n*(n-1)/2;}
function forests(s){
 let F=new Map(),A=[],E=[];
 function dfs(i){
  if(i===s){
   for(let C=0;C<1<<A.length;C++){
    if(A.some((V,x)=>V.length>2&&!(C>>x&1)))continue;
    const seen=new Set(),keys=[];
    function key(x,p){return (C>>x&1?"1":"0")+"("+A[x].filter(y=>y!==p).map(y=>key(y,x)).sort().join("")+")";}
    for(let p=0;p<A.length;p++)if(!seen.has(p)){let Q=[p];seen.add(p);for(let x of Q)for(let y of A[x])if(!seen.has(y)){seen.add(y);Q.push(y);}keys.push(Q.map(x=>key(x,-1)).sort()[0]);}
    const k=keys.sort().join("|");if(!F.has(k))F.set(k,{E:E.map(e=>e.slice()),A:A.map(a=>a.slice()),C,k});
   }
   return;
  }
  const n=A.length;
  for(let a=0;a<=n;a++){
   if(a===n)A.push([]);
   const m=A.length;
   if(A[a].length<3)for(let b=0;b<=m;b++)if(a!==b&&(b<m?A[b].length<3:true)){
    if(b===m)A.push([]);
    let Z=[a],V=new Set(Z);for(let x of Z)for(let y of A[x])if(!V.has(y)){V.add(y);Z.push(y);}
    if(!V.has(b)){add(A,a,b);E.push([a,b]);dfs(i+1);E.pop();A[a].pop();A[b].pop();}
    if(b===m)A.pop();
   }
   if(a===n)A.pop();
  }
 }
 dfs(0);return [...F.values()];
}
const TYPES=Array.from({length:4},(_,n)=>{
 const R=[];function f(k,a){if(a.length===n){const r=[0,1,2].map(c=>a.filter(t=>t===c).length);R.push({a,r,s:a.join(""),z:r[0],d:r[1]+2*r[2]});return;}for(let c=k;c<3;c++)f(c,[...a,c]);}f(0,[]);return R;
});
const types=TYPES[3].filter(x=>x.d);
function pf(q,sum){const R=[];for(let a=0;a<=q;a++)for(let b=0;b<=q-a;b++)for(let c=0;c<=q-a-b;c++){let d=q-a-b-c;if(b+2*c+3*d===sum)R.push([a,b,c,d]);}return R;}
function minmax(A){A=A.slice().sort((a,b)=>a-b);let l=0,h=0;for(let i=0;i<A.length/2;i++)l+=A[i]*A[A.length-1-i];for(let i=0;i<A.length;i+=2)h+=A[i]*A[i+1];return [l,h];}
function zmm(n,m){if(!n&&m)throw [n,m];if(!n)return [0,0];return [(n-m%n)*fx(Math.floor(m/n))+(m%n)*fx(Math.floor(m/n)+1),3*Math.floor(m/3)+fx(m%3)];}
const cacheOff=new Map();
function offRows(n,R){
 let tag=[n,...R].join(",");if(cacheOff.has(tag))return cacheOff.get(tag);
 const out=[],P=[];
 function f(i,rem,A){
  if(i===types.length){if(!rem&&A.every(a=>!a))out.push(P.slice());return;}
  const r=types[i].r;
  for(let c=0;c<=rem;c++){const V=A.map((a,j)=>a-c*r[j]);if(V.some(a=>a<0))break;P.push(c);f(i+1,rem-c,V);P.pop();}
 }
 if(R.every(c=>c>=0))f(0,n,R);cacheOff.set(tag,out);return out;
}
function solve(core,F){
 const [p,q,e]=core,h=e-2*p,s=3*q-e,r=31-p,u=3*p-e, budget=(q-1)*e,budgetP=(p-1)*e;
 const result={core,all:[],F:F.length,forestMoment:0,forestAggregate:0,profileSignatures:0,tests:[0,0,0,0,0],profiles:{},survivingPatterns:{}};
 for(const {A,E,C,k:key} of F){
  const isC=x=>C>>x&1,t=A.map(z=>z.length),DD=A.map(a=>a.filter(x=>!isC(x)).length),CV=A.flatMap((_,i)=>isC(i)?[i]:[]),NV=A.flatMap((_,i)=>isC(i)?[]:[i]);
  const B=CV.length,K=CV.reduce((a,x)=>a+t[x],0),D=2*s-K,KS=E.map(e=>e.reduce((a,x)=>a+isC(x),0)),mixedD=KS.filter(x=>x===1).length,n=h-B;
  if(B>h||NV.length>u)continue;
  const W0=KS.reduce((a,k)=>a+2+k+k*k,0),ordinarySum=2*u-D;
  const M0=3*(e+3*h+W0+Math.max(4*(q-s)+6*(3*h-K),8*(3*h-K)))-5*(2*s+K);
  if(M0>budget)continue;
  result.forestMoment++;
  const G0=E.map(E=>E.reduce((a,x)=>a+2*((isC(x)?3:2)-t[x]),0)),Gsum0=G0.reduce((a,x)=>a+x,0),need=[1,2,3,4,5,6].map(x=>Math.max(0,r-2*x));
  if(s<Math.max(0,r-12)||n<0)continue;
  let possible=false;for(let a=0;a<=n;a++)for(let b=0;b<=n-a;b++){
   const c=n-a-b;
   if((a&&need[0]>s)||(b&&need[1]>s)||(c&&need[2]>s)||a*need[0]+b*need[1]+c*need[2]>Gsum0)continue;
   if(a+2*b+3*c+mixedD<=2*ordinarySum+mixedD)possible=true;
  }
  if(!possible)continue;
  result.forestAggregate++;
  let on=new Array(A.length).fill(null);
  let Wswap=0;
  function ww(n,j){return n*(n-1)+2*j*(n-1)+j*(j-1);}
  for(let x=0;x<A.length;x++){const degree=isC(x)?3:2;Wswap+=ww(degree,degree-t[x]);}
  Wswap+=(h-B)*24+(u-NV.length)*8;
  const Sswap=e+3*(q-s),lossDirectSwap=4*u-D;
  const lossDswap=E.reduce((S,line)=>{
   const c=line.filter(x=>!isC(x)).length;return S+line.reduce((b,x)=>b+(isC(x)?c*(5-t[x]):Math.max(0,c-1)*(3-t[x])),0);
  },0);
  const lossD0=E.reduce((a,L)=>a+L.reduce((b,x)=>b+A[x].filter(y=>!L.includes(y)).reduce((c,y)=>c+1+isC(y),0),0),0);
  let countForest=0;
  for(const p0 of pf(q-s,ordinarySum)){
   const RO=[3*p0[0],2*p0[1],p0[2]],mix=2*(p0[1]+p0[2])+mixedD;
   if(mix<n+mixedD)continue;
   const W=p0.reduce((a,c,i)=>a+c*ww(3,3-i),W0);
   const lossOrdinarySwap=p0.reduce((a,n,c)=>a+n*(4*c*(3-c)+2*c*Math.max(0,c-1)),0);
   function f(i,R,onD,lossOrd,onZ,reduceSwap){
    if(i<CV.length){
     const x=CV[i];
     for(let xT of TYPES[3-t[x]]){
      let V=R.map((v,j)=>v-xT.r[j]);if(V.some(v=>v<0)) continue;
      const d=xT.d+DD[x];
      if(onD+d>mix-n)continue;
      on[x]=xT;f(i+1,V,onD+d,lossOrd+t[x]*(4*(3-t[x])-xT.d),onZ+xT.z*(d+2*t[x]),reduceSwap+t[x]*xT.d);on[x]=null;
     }return;
    }
    result.tests[0]++;
    const loss=(2*s+K)+lossD0+lossOrd+NV.reduce((a,x)=>a+4*t[x]*(2-t[x]),0);
    if(3*(e+3*h+W)-loss>budget)return;
    result.tests[1]++;
    if(3*(Sswap+Wswap)-lossDirectSwap-lossDswap-lossOrdinarySwap+reduceSwap>budgetP)return;
    result.tests[2]++;
    const G=E.map(E=>E.reduce((a,x)=>a+2*((isC(x)?3:2)-t[x])-(isC(x)?on[x].d:0),0)).sort((a,b)=>a-b);
    const D4=E.reduce((a,[x,y])=>a+(on[x]?.z||0)*(on[y]?.z||0),0);
    for(const off of offRows(n,R)){
     if(off.reduce((a,c,j)=>a+c*types[j].d,onD)!==mix)throw [p0,R,off,mix];
     const demand=off.flatMap((c,j)=>Array(c).fill(Math.max(0,r-2*types[j].d))).sort((a,b)=>b-a);
     let dsum=0,ok=true;for(let i=0;i<demand.length;i++){dsum+=demand[i];if(dsum>G.reduce((a,g)=>a+Math.min(g,i+1),0)){ok=false;break;}}
     if(!ok)continue;
     result.tests[3]++;
     const slack=off.reduce((a,c,j)=>a+c*types[j].z*types[j].d,onZ)-(31-q)*p0[0];
     if(slack<0)continue;
     result.tests[4]++;
     const Q=[...CV.map(x=>({...on[x],c:1})),...types.map((x,i)=>({...x,c:off[i]}))],
      F2=Q.reduce((a,x)=>a+x.c*fx(x.z),0),
      [zL,zH]=zmm(p0[0],2*F2),[l,H]=minmax(Q.flatMap(x=>Array(x.c*x.r[1]).fill(x.z))),M=fx(p0[0]),
      bot=F2+D4+zL+l,top=F2+D4+zH+H;
     if(bot>M||top<M-Math.floor(slack/2))continue;
     const pkey=p0.join(",");
     if(!result.profiles[pkey])result.profiles[pkey]={n:0,first:{key,KS,on:CV.map(x=>on[x].s),off,slack,bot,top}};
     result.all.push({p0,off,slack,bot,top,E,A,C,key,on:CV.map(x=>on[x].s),CV});result.profiles[pkey].n++;result.profileSignatures++;countForest++;
    }
   }
   f(0,RO,0,0,0,0);
  }
  if(countForest)result.survivingPatterns[key]=countForest;
 }
 return result;
}

function permutations(A){return A.length?A.flatMap((a,i)=>permutations(A.filter((_,j)=>j!==i)).map(x=>[a,...x])):[[]];}
function keyOf(B){
 let best=null;
 const n=B.A.length, ids=Array.from({length:n},(_,i)=>i),s=ids.map(i=>B.CV.includes(i)?B.on[B.CV.indexOf(i)]:"X");
 for(let Q of permutations(ids)){
  const L=Q.map(v=>s[v]).join("/")+":"+
   B.E.map(([a,b])=>{let x=Q.indexOf(a),y=Q.indexOf(b);return [Math.min(x,y),Math.max(x,y)].join(",");}).sort().join("/");
  if(best===null||L<best)best=L;
 }
 return B.p0.join()+"/"+B.off.join()+"/"+best;
}

function cutsFor(u,types){const [n,p1,p2,p3]=u.p0;
const candidate=types.flatMap((t,i)=>u.off[i]&&12-3*t.d-t.z*(5-t.d)-t.r[1]>=0?[i]:[]);
const cuts=[];
for(let mask=1;mask<(1<<candidate.length);mask++){
 const Q=new Set(candidate.filter((_,j)=>mask>>j&1));const X=[...Q];
 const need=X.reduce((q,i)=>{const t=types[i];return q+u.off[i]*(12-3*t.d-t.z*(5-t.d)-t.r[1]);},0);
 if(!need)continue;
 const owner=[],nonowner=[],offModes=[];
 for(let j=0;j<types.length;j++)if(u.off[j]){const t=types[j];(Q.has(j)?owner:nonowner).push(...Array(u.off[j]*t.r[1]).fill(t.d-2));if(t.z)offModes.push([t.d,+Q.has(j)]);}
 const onW=[];
 for(const t of u.on){
  const d=+t[0]+ +t[1];nonowner.push(...Array([...t].filter(x=>x==='1').length).fill(d-1));
  onW.push(...Array([...t].filter(x=>x==='0').length).fill(d+2));
 }
 owner.sort((a,b)=>b-a);nonowner.sort((a,b)=>b-a);
 const sum=(a,n)=>a.slice(0,n).reduce((p,v)=>p+v,0);
 let fav=-Infinity,favDetail=null;
 const m2=X.reduce((q,j)=>q+u.off[j]*types[j].r[2],0);
 const cat=[[0,0],[1,0],[2,0],[0,1],[1,1],[0,2]], memo=new Map();
 function mate(a){
  const key=a.join();if(memo.has(key))return memo.get(key);
  const i=a.findIndex(Boolean);if(i<0)return 0;
  a[i]--;let ans=-Infinity;
  for(let j=i;j<a.length;j++)if(a[j]){
   a[j]--;
   const benefit=cat[i][0]*cat[j][1]+cat[j][0]*cat[i][1];
   ans=Math.max(ans,benefit+mate(a));a[j]++;
  }
  a[i]++;memo.set(key,ans);return ans;
 }
 for(let r=0;r<=owner.length;r+=2)if(owner.length-r<=nonowner.length){
  const pairing=sum(owner,r)+sum(nonowner,owner.length-r);
  const a=[p1-owner.length+r/2,owner.length-r,r/2,2*(p2-m2),2*m2,3*p3];
  if(a.some(v=>v<0))continue;
  const handles=mate(a);
  if(pairing+handles>fav){fav=pairing+handles;favDetail={pairing,handles,r};}
 }
 cuts.push({names:new Set(X.map(i=>types[i].s)),need,fav});
 }
 return cuts;
}
function makeJoint(B,types,bound=18000){
 const off=B.off,[_,p1,p2,p3]=B.p0;
 const A=types.flatMap((t,i)=>off[i]?[{i,name:t.s,w:t.d-2,z:t.z,s1:off[i]*t.r[1],s2:2*off[i]*t.r[2],need:off[i]*(12-3*t.d-t.z*(5-t.d)-t.r[1])}]:[]);
 const n=A.length;
 for(const t of B.on)A.push({i:-1,name:t,w:+t[0]+ +t[1]-1,z:[...t].filter(c=>c==='0').length,s1:[...t].filter(c=>c==='1').length,s2:2*[...t].filter(c=>c==='2').length,need:0});
 const slots=A.map(a=>a.s2), cuts=cutsFor(B,types);
 const byType=new Map(A.filter(a=>a.i>=0).map((a,i)=>[a.name,i]));
 const mats=[];
 for(let u=0;u<=Math.min(p1,2*p2);u++)for(let v=0;v<=Math.min(p1-u,3*p3);v++)for(let w=0;w<=Math.min(2*p2-u,3*p3-v);w++){
  const a=p1-u-v,b=2*p2-u-w,c=3*p3-v-w;
  if(a<0||b<0||c<0||((a|b|c)&1))continue;
  mats.push({c1:[a,u,v],c2:[u,b,w]});
 }
 let nodes=0,cap=false,cache=new Map;
 function judge(bags){
  const M=B.p0[0]*(B.p0[0]-1)/2, F2=A.reduce((q,x)=>q+(x.z===2?(x.i<0?1:off[x.i]):0),0), D4=A[n].z*A[n+1].z, F4zero=bags.reduce((q,b)=>q+b.z,0);
  const low=Math.max(0,M-Math.floor(B.slack/2)-F2-D4-F4zero), high=M-F2-D4-F4zero;
  const R=A.slice(0,n).map(x=>x.need);
  for(const z of bags)for(const x of z.R)if(x.idx<0)R[byType.get(x.a)]-=z.eps-Number(!!z.m);
  for(const c of cuts){let z=0;for(const b of bags)for(const x of b.R)if(x.idx<0&&c.names.has(x.a))z+=b.eps-Number(!!b.m);if(z+c.fav<c.need)return false;}
  if(cache.has(R.join()+'|'+low+'|'+high))return cache.get(R.join()+'|'+low+'|'+high);
  function hit(){if(++nodes>bound){cap=true;return true;}return false;}
  for(const mat of mats){
   const memo=new Set;
   const f2=new Map;
   function alloc(i,a,b,r){
    if(i===A.length)return !a&&!b;
    const key=[i,a,b,r.slice(i).join()].join("|");
    if(f2.has(key))return f2.get(key);
    if(hit())return false;
    const k=slots[i],lo=i<n?r[i]:0;
    for(let y=Math.min(k,b);y>=0;y--)for(let x=Math.min(k-y,a);x>=0;x--)if(x+2*y>=lo&&alloc(i+1,a-x,b-y,r)){
     f2.set(key,true);return true;
    }
    f2.set(key,false);return false;
   }
   function next(S,K,r,pairs){
    if(hit())return false;
    const key=S.join()+"|"+K.join()+"|"+r.join()+"|"+pairs;
    if(pairs>high)return false;
    const W=A.flatMap((a,i)=>Array(S[i]).fill(a.z)).sort((a,b)=>a-b);
    let L=0,H=0;for(let j=0;j<W.length/2;j++)L+=W[j]*W[W.length-1-j];
    for(let j=0;j<W.length;j+=2)H+=W[j]*W[j+1];
    if(pairs+H<low||pairs+L>high)return false;
    if(memo.has(key))return false;memo.add(key);
    const maxk=K[2]?2:K[1]?1:0;
    const maxw=Math.max(...A.flatMap((a,i)=>S[i]?[a.w]:[]),-2);
    const c2top=mat.c2[2]?2:mat.c2[1]?1:0;
    for(let i=0;i<n;i++)if(r[i]>S[i]*(maxw+maxk)+slots[i]*c2top)return false;
    let i=-1;for(let j=0;j<n;j++)if(S[j]&&(i<0||r[j]-slots[j]*c2top>r[i]-slots[i]*c2top))i=j;
    if(i<0)i=S.findIndex(Boolean);
    if(i<0)return alloc(0,mat.c2[1],mat.c2[2],r);
    S[i]--;
    const order=A.map((x,j)=>j).filter(j=>S[j]).sort((a,b)=>A[b].w-A[a].w);
    for(let k=2;k>=0;k--)if(K[k]){
     K[k]--;
     for(const j of order){
      const q=r.slice();if(i<n)q[i]-=A[j].w+k;if(j<n)q[j]-=A[i].w+k;
      S[j]--;
      if(next(S,K,q,pairs+A[i].z*A[j].z)){S[j]++;K[k]++;S[i]++;return true;}
      S[j]++;
      if(cap){K[k]++;S[i]++;return false;}
     }
     K[k]++;
    }
    S[i]++;
    return false;
   }
   if(next(A.map(x=>x.s1),mat.c1.slice(),R,0)){cache.set(R.join()+'|'+low+'|'+high,true);return true;}
   if(cap)return false;
  }
  cache.set(R.join()+'|'+low+'|'+high,false);return false;
 }
 return {judge,get cap(){return cap;},get nodes(){return nodes;}};
}

function check(B,types,CAP=500000,mode='composite',wall=9500){
 const {p0,off,slack,E,A,C,CV,on}=B,n=p0[0],s=E.length;
 const pc=x=>{let n=0;while(x){x&=x-1;n++;}return n;};
 const desc=(a,d,t,z,c,copy,m=0,idx=-1)=>({a,d,t,z,c,copy,m,idx,w:d+2*t});
 const DD=CV.map(i=>A[i].filter(y=>!(C>>y&1)).length);
 const onP=CV.map((u,i)=>{
  const a=on[i],t=A[u].length,d=[...a].reduce((n,i)=>n+Number(i),DD[i]),z=[...a].filter(s=>s==="0").length,c=[...a].filter(s=>s==="1").length;
  let m=0;E.forEach((e,i)=>{if(e.includes(u))m|=1<<i;});
  return desc(a,d,t,z,c,1,m,u);
 });
 const offP=types.flatMap((x,i)=>off[i]?[desc(x.s,x.d,0,x.z,x.r[1],off[i])]:[]);
 const U=[...onP,...offP],Z=U.filter(u=>u.z), initial=Z.map(x=>x.z*x.copy),bags=[],stats={n:0,bag:0,shared:0,route:0,cap:false,w:null};
 const M=n*(n-1)/2, vals=U.flatMap(u=>Array(u.c*u.copy).fill(u.z)).sort((a,b)=>a-b);
 let l1=0,h1=0;for(let i=0;i<vals.length/2;i++)l1+=vals[i]*vals[vals.length-1-i];for(let i=0;i<vals.length;i+=2)h1+=vals[i]*vals[i+1];
 const F2=Z.reduce((a,u)=>a+(u.z===2?u.copy:0),0), D4=E.reduce((a,[u,v])=>a+(onP.find(p=>p.idx===u)?.z||0)*(onP.find(p=>p.idx===v)?.z||0),0);
 const relBase=F2+D4,lo=Math.max(0,M-Math.floor(slack/2)-relBase-h1),hi=M-relBase-l1;
 const Ddef=E.map(L=>L.filter(x=>!(C>>x&1)).length),Dmax=E.map(L=>L.reduce((s,x)=>s+((C>>x&1)?0:2-A[x].length),0)),Dmid=E.map((_,i)=>"D"+i);
 let options=[];
 function forestPath(a,b){return a===b||A[a].includes(b)||A[a].some(x=>A[x].includes(b));}
 for(let a=0;a<Z.length;a++)for(let b=a;b<Z.length;b++)for(let c=b;c<Z.length;c++){
  const T=[a,b,c],R=T.map(i=>Z[i]),eps=R.reduce((s,u)=>s+u.w,0)-5,k=R.filter(u=>u.z===2).length;
  if(eps<0)continue;
  const cnt=Z.map((_,i)=>T.filter(x=>x===i).length);if(cnt.some((x,i)=>x>Z[i].copy))continue;
  if(R.some((u,j)=>u.idx>=0&&R.slice(j+1).some(v=>v.idx>=0&&forestPath(u.idx,v.idx))))continue;
  const otherViaDon=R.reduce((s,u)=>s+(u.idx<0?0:A[u.idx].reduce((s,y)=>s+(onP.find(p=>p.idx===y)?.z||0),0)),0);
  if(3*k+2*R.reduce((s,x)=>s+x.c,0)+otherViaDon<n-1-eps)continue;
  let m=R.reduce((s,u)=>s|u.m,0),d=R.reduce((s,u)=>s+u.d,0),z=k*(k-1)/2;
  options.push({T,R,eps,cnt,m,d,z});
 }
 const wtype=Z.findIndex(x=>x.a==="001");
 const handles=[...(p0[1]>=2?[{c:1,b:0,key:"ordinary1"}]:[]),...(p0[2]?[{c:2,b:0,key:"ordinary2"}]:[]),...(p0[3]?[{c:3,b:0,key:"ordinary3"}]:[]),...Ddef.flatMap((c,i)=>c&&Dmax[i]?[{c,b:1<<i,key:Dmid[i]}]:[])];
 const J=makeJoint(B,types,7000);
 const start=Date.now();
 function stop(){const n=++stats.n;return (n>CAP||(wall>0&&n%256===0&&Date.now()-start>wall))&&(stats.cap=true);}
 function bagsGo(idx,count,P,f){
  if(stop())return true;
  if(f>hi||f+3*count<lo)return false;
  if(!count){if(P.some(Boolean))return false;stats.bag++;if(J.judge(bags)){stats.w={w:true};return true;}if(J.cap){stats.cap=true;return true;}return false;}
  for(let j=idx;j<options.length;j++){
   const x=options[j],Q=P.map((x,i)=>x-options[j].cnt[i]);if(Q.some(x=>x<0))continue;
   if(x.R.some(p=>p.idx>=0)){
    const charged=bags.filter(b=>b.R.some(p=>p.idx>=0));
    charged.push(x);
    const used=Z.map(p=>p.idx>=0?0:charged.reduce((q,b)=>q+b.R.filter(v=>v===p).length,0));
    if(used.some((v,i)=>v>Z[i].copy))continue;
   }
   bags.push(x);if(bagsGo(j,count-1,Q,f+x.z))return true;bags.pop();
  }
  return false;
 }

 bagsGo(0,n,initial,0);return {...stats,joint:J.nodes};
}

const typed=solve([29,26,77],forests(1)).all,H=new Map();
for(const b of typed){const k=keyOf(b);if(!H.has(k))H.set(k,b);}
const U=[...H.values()];
if(typed.length!==963||U.length!==636)throw [typed.length,U.length];


const summary={closed:[],cap:[],ok:[],nodes:0,joint:0};
const GO=U.map((_,i)=>i);
for(const i of GO)if(U[i].C===3){
 const x=check(U[i],types,5000,"composite",0);
 summary[x.cap?"cap":x.w?"ok":"closed"].push(i);summary.nodes+=x.n;summary.joint+=x.joint;
}
if(summary.closed.length!==62||summary.cap.length!==191||summary.ok.length!==290||summary.nodes!==155572||summary.joint!==1602628)throw summary;
console.log(JSON.stringify(summary));
