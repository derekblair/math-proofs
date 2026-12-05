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

const typed=solve([29,26,77],forests(1)).all,H=new Map();
for(const b of typed){const k=keyOf(b);if(!H.has(k))H.set(k,b);}
const U=[...H.values()];
if(typed.length!==963||U.length!==636)throw [typed.length,U.length];



const fx2=n=>n*(n-1)/2;
function packTest(u){
 const [p0,p1,p2,p3]=u.p0;
 const slots=[[],[],[],[]];
 for(let i=0;i<types.length;i++)if(u.off[i]){
  const t=types[i];for(const c of t.s)slots[+c].push(...Array(u.off[i]).fill(8-t.d+ +c));
 }
 const charge=u.on.length, primaryD=[], extra=charge===2?2:1;
 for(const z of u.on){const d=+z[0]+ +z[1];primaryD.push(8-d);for(const c of z)slots[+c].push(4+extra-d+ +c);}
 const choices=charge===2?[[]]:charge===1?[1,2,3].map(x=>[x]):[1,2,3].flatMap(x=>[x, x+1,x+2].filter(y=>y<=3).map(y=>[x,y]));
 const cases=[];
 let best=Infinity, chosen=null;
 for(const dc of choices){
 const D=primaryD.concat(dc.map(c=>5-c));
 const ds=[p1,2*p2,3*p3];for(const v of dc)ds[v-1]--;
 if(ds.some(v=>v<0))continue;
 for(let a=0;a<=Math.min(ds[0],ds[1]);a++)for(let b=0;b<=Math.min(ds[0]-a,ds[2]);b++)
 for(let c=0;c<=Math.min(ds[1]-a,ds[2]-b);c++){
  const d=ds[0]-a-b,e=ds[1]-a-c,f=ds[2]-b-c;
  if((d|e|f)&1)continue;
  const X=[[d,a,b],[a,e,c],[b,c,f]], counts=u.p0, ms=[Math.max(...D)];
  let L=D[0]*D[1];
  for(let k=0;k<4;k++){
   if(!counts[k])continue;
   const Z=slots[k].slice();
   if(k){for(let j=1;j<=3;j++)Z.push(...Array(X[k-1][j-1]).fill(5-j));for(const v of dc)if(v===k)Z.push(charge===1?2:1);}
   if(Z.length!==3*counts[k])throw [Z,k,u];
   Z.sort((a,b)=>b-a);ms.push(...Z.slice(0,counts[k]));
   const S=Z.reduce((a,b)=>a+b,0), Q=Z.reduce((a,b)=>a+b*b,0), n=counts[k], a0=Math.floor(S/n), r=S%n;
   L+=((n-r)*a0*a0+r*(a0+1)**2-Q)/2;
  }
  ms.sort((a,b)=>a-b);
  const cap=ms.reduce((a,m,i)=>a+m*i,0),gap=L-cap;
  if(gap<best){best=gap;chosen={L,cap,x:[a,b,c],dc,ms};}
  cases.push(gap);
 }
 }
 return {best,chosen,cases:cases.length};
}
const kept=[];
for(let i=0;i<U.length;i++)kept.push({i,k:U[i].on.length,p:U[i].p0,...packTest(U[i])});
const by={};
const receipts=kept.map(x=>[x.i,x.k,x.best,x.cases]);
for(const x of kept){
 const z=by[x.k]??={rows:0,charges:0,minimumGap:Infinity};
 z.rows++;z.charges+=x.cases;z.minimumGap=Math.min(z.minimumGap,x.best);
 if(!x.cases||x.best<=0)throw x;
}
const expected={0:{rows:2,charges:5,minimumGap:268},1:{rows:91,charges:366,minimumGap:129},2:{rows:543,charges:1862,minimumGap:96}};
if(JSON.stringify(by)!==JSON.stringify(expected))throw by;
console.log(JSON.stringify({typed:typed.length,orbits:U.length,by,receipts}));
