"use strict";
"use strict";
const D=65536n;
function lb(h,e){let lo=D,hi=2n*D;while(hi-lo>1){const m=(lo+hi)>>1n;if(m**BigInt(e)<=D**BigInt(e)<<(3n*BigInt(h)))lo=m;else hi=m;}return lo;}
function f(x,y){return D**4n+x*D**3n+x*y*D**2n+x*x*y*D+x*x*y*y;}
let cores=[];
for(let p=0;p<=35;p++)for(let q=0;q<=31;q++)for(let e=0;e<=93;e++)if(Math.max(2*p,2*q,p+q+27)<=e&&e<=Math.min(3*p,3*q)){
 const x=lb(e-2*p,e),y=lb(e-2*q,e);if(BigInt(q)*D**4n>=f(x,y)&&BigInt(p)*D**4n>=f(y,x))cores.push([p,q,e]);}


const moments=cores.map(([p,q,e])=>{let h=e-2*p,s=3*q-e,S=e+3*h,W=Math.max(4*q+18*h-8*s,24*h-8*s);return [p,q,e,3*(S+W)-20*s,(q-1)*e];});
function add(A,a,b){A[a].push(b);A[b].push(a);}
function fx(n){return n*(n-1)/2;}

function forests(s){
 function key(A,C){
  const used=new Set(), K=[];
  function root(x,p){return ((C>>x)&1)+"("+A[x].filter(y=>y!==p).map(y=>root(y,x)).sort().join("")+")";}
  for(let v=0;v<A.length;v++)if(!used.has(v)){let Q=[v];used.add(v);for(const x of Q)for(const y of A[x])if(!used.has(y)){used.add(y);Q.push(y);}K.push(Q.map(x=>root(x,-1)).sort()[0]);}
  return K.sort().join("|");
 }
 let P=[{A:[],E:[]}];
 for(let r=0;r<s;r++){
  const next=new Map();
  for(const {A,E} of P){
   const n=A.length;
   for(let a=0;a<=n;a++)for(let b=a+1;b<=n+1;b++){
    if(b===n+1&&a!==n)continue;
    if((A[a]?.length??0)>=3||(A[b]?.length??0)>=3)continue;
    const Q=[a],V=new Set(Q);
    for(const x of Q)for(const y of A[x]??[])if(!V.has(y)){V.add(y);Q.push(y);}
    if(V.has(b))continue;
    const H=A.map(z=>z.slice());while(H.length<=b)H.push([]);
    add(H,a,b);
    const k=key(H,0);if(!next.has(k))next.set(k,{A:H,E:[...E,[a,b]]});
   }
  }
  P=[...next.values()];
 }
 const F=new Map();
 for(const {A,E} of P)for(let C=0;C<1<<A.length;C++){
  if(A.some((a,x)=>a.length>2&&!(C>>x&1)))continue;
  const k=key(A,C);if(!F.has(k))F.set(k,{A,E,C,k});
 }
 if(s===5)for(let C=0;C<32;C++){
  const E=Array.from({length:5},(_,i)=>[i,(i+1)%5]);
  const A=Array.from({length:5},(_,i)=>[(i+4)%5,(i+1)%5]);
  F.set('cycle:'+C,{E,A,C,k:'cycle:'+C});
 }

 if(s===6){
  const shapes=[
   Array.from({length:6},(_,i)=>[i,(i+1)%6]),
   [...Array.from({length:5},(_,i)=>[i,(i+1)%5]),[0,5]],
   [...Array.from({length:5},(_,i)=>[i,(i+1)%5]),[5,6]],
  ];
  for(let i=0;i<shapes.length;i++){
   const E=shapes[i],n=1+Math.max(...E.flat()),A=Array.from({length:n},()=>[]);
   for(const [a,b] of E)add(A,a,b);
   for(let C=0;C<1<<n;C++)if(!A.some((z,x)=>z.length>2&&!(C>>x&1))){
    const k='cyclic:'+i+':'+C;F.set(k,{A,E,C,k});
   }
  }
 }
 return [...F.values()];
}
const TYPES=Array.from({length:4},(_,n)=>{
 const R=[];function f(k,a){if(a.length===n){const r=[0,1,2].map(c=>a.filter(t=>t===c).length);R.push({a,r,s:a.join(""),z:r[0],d:r[1]+2*r[2]});return;}for(let c=k;c<3;c++)f(c,[...a,c]);}f(0,[]);return R;
});
const types=TYPES[3];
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
 const result={core,all:[],packing:{n:0,excluded:0,charges:0,min:Infinity,rootAdded:0,rootByType:{},escapeProfiles:{},examples:[]},F:F.length,forestMoment:0,forestAggregate:0,profileSignatures:0,tests:[0,0,0,0,0],profiles:{},survivingPatterns:{}};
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
   if(r>s&&mix<n+mixedD)continue;
   const W=p0.reduce((a,c,i)=>a+c*ww(3,3-i),W0);
   const lossOrdinarySwap=p0.reduce((a,n,c)=>a+n*(4*c*(3-c)+2*c*Math.max(0,c-1)),0);
   function f(i,R,onD,lossOrd,onZ,reduceSwap){
    if(i<CV.length){
     const x=CV[i];
     for(let xT of TYPES[3-t[x]]){
      let V=R.map((v,j)=>v-xT.r[j]);if(V.some(v=>v<0)) continue;
      const d=xT.d+DD[x];
      if(onD+d>mix-(r>s?n:0))continue;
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
     const typed={p0,off,slack,bot,top,E,A,C,key,on:CV.map(x=>on[x].s),CV};
     const T=makePack67(typed),P=result.packing;P.n++;P.charges+=T.seen;P.min=Math.min(P.min,T.min);
     if(T.min>0)P.excluded++;
     else if((types[0].s==='000'&&typed.off[0]&&q+74>3*p+3*s)||(types[1].s==='001'&&typed.off[1]&&q+74>3*p+5+3*s)){P.excluded++;P.rootAdded++;const k=typed.off[0]&&q+74>3*p+3*s?'000':'001';P.rootByType[k]=(P.rootByType[k]||0)+1;}
     else {P.escapeProfiles[pkey]=(P.escapeProfiles[pkey]||0)+1;if(P.examples.length<4)P.examples.push([typed,T]);}
     result.profiles[pkey].n++;result.profileSignatures++;countForest++;
    }
   }
   f(0,RO,0,0,0,0);
  }
  if(countForest)result.survivingPatterns[key]=countForest;
 }
 return result;
}



function makePack67(u){
 const slots=[[],[],[],[]], z=[[],[],[],[]], D=[];
 const {A,E,C,CV,on,off,p0}=u;
 const deg=x=>2+((C>>x)&1);
 const onDef=A.flatMap((a,x)=>a.length===1&&deg(x)===2?[x]:[]);
 for(let i=0;i<types.length;i++)if(off[i]){
  const t=types[i];
  for(const c of t.s)slots[+c].push(...Array(off[i]).fill(8-t.d+ +c));
 }
 for(let j=0;j<CV.length;j++){
  const x=CV[j], a=on[j];
  const O=A[x].reduce((q,y)=>q+deg(y)-1,0), S=4*a.length-[...a].reduce((a,b)=>a+Number(b),0)+O;
  for(const c of a)slots[+c].push(S-4+ +c);
 }
 const named=new Int8Array(A.length).fill(-1);
 let seen=0,min=Infinity,w=null;
 function assign(row,avail){
  if(row<onDef.length){
   const x=onDef[row],b=deg(A[x][0])-1;
   for(let c=1;c<=3;c++)if(avail[c-1]){
    avail[c-1]--;named[x]=c;z[c].push(b);
    assign(row+1,avail);z[c].pop();avail[c-1]++;
   }
   return;
  }
  D.length=0;
  for(const E0 of E){
   const B=E0.map((x,i)=>{
    const fromD=A[x].reduce((q,y)=>q+deg(y)-1,0) -(deg(E0[1-i])-1);
    if(deg(x)===2)return fromD+(A[x].length===1?5-named[x]:0);
    const a=on[CV.indexOf(x)];
    return fromD+4*a.length-[...a].reduce((a,b)=>a+Number(b),0);
   });
   D.push(B);
  }
  const [A0,A1,A2]=avail;
  for(let a=0;a<=Math.min(A0,A1);a++)for(let b=0;b<=Math.min(A0-a,A2);b++)for(let c=0;c<=Math.min(A1-a,A2-b);c++){
   const d=A0-a-b,e=A1-a-c,f=A2-b-c;if((d|e|f)&1)continue;
   const X=[[d,a,b],[a,e,c],[b,c,f]],ms=D.map(b=>Math.max(...b));
   let L=D.reduce((q,b)=>q+b[0]*b[1],0);
   for(let k=0;k<4;k++)if(p0[k]){
    const B=slots[k].concat(z[k]);
    if(k)for(let j=1;j<=3;j++)B.push(...Array(X[k-1][j-1]).fill(5-j));
    if(B.length!==3*p0[k])throw {B,k,u};
    B.sort((a,b)=>b-a);ms.push(...B.slice(0,p0[k]));
    const S=B.reduce((a,b)=>a+b,0),Q=B.reduce((a,b)=>a+b*b,0),n=p0[k],q=Math.floor(S/n),r=S%n;
    L+=((n-r)*q*q+r*(q+1)**2-Q)/2;
   }
   ms.sort((a,b)=>a-b);
   const cap=ms.reduce((a,m,i)=>a+m*i,0), g=L-cap;seen++;
   if(g<min){min=g;w={L,cap,charge:[a,b,c],named:[...named],ms};}
  }
 }
 assign(0,[p0[1],2*p0[2],3*p0[3]]);
 return {seen,min,w};
}

const FF=new Map(); const S67=[];
for(const [p,q,e,m,b] of moments)if(m<=b&&e<3*q){
 const s=3*q-e;if(!FF.has(s))FF.set(s,forests(s));const r=solve([p,q,e],FF.get(s));const t=r.packing;console.log(JSON.stringify([r.core,r.F,r.forestAggregate,t.n,t.excluded,t.min,t.charges,t.rootAdded,t.rootByType,t.escapeProfiles,t.examples.slice(0,3)]));S67.push(r);
}

