'use strict';
const assert=require('node:assert/strict');
const pop=x=>{let p=0;for(;x;x&=x-1)p++;return p;};
function independent(A,m){return A.every((v,i)=>!(m>>i&1)||!(v&m));}
const maskCache={}; function masks(n,k){const key=n*13+k;if(maskCache[key])return maskCache[key];const out=[];for(let i=0;i<1<<n;i++)if(pop(i)===k)out.push(i);return maskCache[key]=out;}
function colors(A){
 let c=A.map(pop),prev=-1;
 while(true){
  const sig=A.map((v,i)=>[c[i],...c.filter((_,j)=>v>>j&1).sort((a,b)=>a-b)].join(','));
  const uni=[...new Set(sig)].sort();
  c=sig.map(s=>uni.indexOf(s));
  if(uni.length===prev)return [uni.join(';')+'|'+c.slice().sort((a,b)=>a-b).join(','),c];
  prev=uni.length;
 }
}
function equivalent(A,B,ca,cb){
 const n=A.length, image=Array(n).fill(-1);let used=0;
 function rec(left){
  if(left===0)return true;
  let q=-1, choices=0,best=Infinity;
  for(let i=0;i<n;i++)if(image[i]<0){
   let cmp=0;
   for(let j=0;j<n;j++)if(cb[j]===ca[i]&&!(used>>j&1)){
    let ok=true;
    for(let k=0;k<n;k++)if(image[k]>=0&&((A[i]>>k&1)!==(B[j]>>image[k]&1))){ok=false;break;}
    if(ok)cmp|=1<<j;
   }
   const count=pop(cmp);if(count===0)return false;
   if(count<best){best=count;choices=cmp;q=i;if(best===1)break;}
  }
  for(let s=choices;s;s&=s-1){
   const bit=s&-s,j=31-Math.clz32(bit);
   image[q]=j;used|=bit;
   if(rec(left-1))return true;
   image[q]=-1;used^=bit;
  }
  return false;
 }
 return rec(n);
}
function atlas(limit){
 const out=[[[]]];
 for(let size=1;size<=limit;size++){
  const buckets=new Map(),next=[];
  const f=masks(size-1,4);
  for(const A of out[size-1]){
   const I4=f.filter(m=>independent(A,m));
   const d=A.map(pop);
   for(let N=0;N<1<<(size-1);N++){
    if(pop(N)>4||!independent(A,N)||d.some((a,j)=>a===4&&(N>>j&1))||I4.some(i=>!(i&N)))continue;
    const G=A.map((v,i)=>v|((N>>i&1)<<(size-1))).concat(N);
    const [key,c]=colors(G);
    let b=buckets.get(key);if(!b){b=[];buckets.set(key,b);}
    if(b.some(([H,h])=>equivalent(G,H,c,h)))continue;
    b.push([G,c]);next.push(G);
   }
  }
  out.push(next);
 }
 return out;
}
const bonusAt=[0,0,3,6,12,18,25,32,43,54];
const minPenalty=[17,24,34,44,57,70,84,98,116,134];
for(let h=0;h<10;h++)assert.equal(bonusAt[h],Math.min(...minPenalty.map((x,j)=>j>=h?x-17-7*j:Infinity)));
const G=atlas(12);
assert.deepEqual(G.map(L=>L.length),[1,1,2,3,7,13,32,71,179,290,313,105,12]);

const J4=masks(12,4),profiles={},cache=new Map();
function badColorability(a,F) {
 const V=Array.from({length:12},(_,i)=>i).filter(i=>F>>i&1);
 const L=V.map(i=>V.reduce((m,j,h)=>m|((a[i]>>j&1)<<h),0));
 const [key,c]=colors(L);let B=cache.get(key);if(!B){B=[];cache.set(key,B);}
 for(const [H,h,r] of B)if(equivalent(L,H,c,h))return r;
 const E=[];for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++)if(L[i]>>j&1)E.push((1<<i)|(1<<j));
 const result=E.length>0&&hasUnsat(E,L.length);
 B.push([L,c,result]);return result;
}
function hasUnsat(E,n){
 const k=E.length,N=1<<k,full=N-1;
 const clauses=Array.from({length:1<<n},(_,x)=>{let R=0,B=0;E.forEach((e,i)=>{if((x&e)===e)R|=1<<i;if(!(x&e))B|=1<<i;});return [R,B];});
 for(let x=0;x<N/2;x++){if(!clauses.some(([r,b])=>!(r&x)&&!(b&(full^x))))return true;}
 return false;
}

function process(a,F,X,delta,record){
 const active=F|X,p=pop(active)-3,k=29-p,d=a.map(pop),J=J4.filter(m=>(m&active)===m&&independent(a,m)&&pos(m).every(i=>d[i]));
 const ed=[]; for(let i=0;i<12;i++)if(F>>i&1) for(let j=i+1;j<12;j++)if((F&a[i])>>j&1)ed.push([i,j]);
 function oldPass(){
 for(const w of J){let K=0,I=0,M=0,Hwing=0,bonus=0;
  for(let i=0;i<12;i++){if(w>>i&1){K+=pop(a[i]&(active^w));I+=pop(a[i]&~active);Hwing+=d[i];bonus+=bonusAt[d[i]]}else if(active>>i&1) M+=4-d[i];}
  const H=Math.max(Hwing,5*p-33+K+M+2*I+delta),E=Math.floor((1166-7*k-H)/2);
  if(17*k+7*H+bonus>33*E-15794)return true;
 }
 return false;
 }
 if(oldPass()||!badColorability(a,F))return null;
 const A=a.map((v,i)=>F>>i&1?v&F:0);
 const counts=[0,0,0,0];
 function step(e){
  if(e!==ed.length){
    const [i,j]=ed[e];
    step(e+1);
    if(pop(A[i])>2&&pop(A[j])>2){A[i]^=1<<j;A[j]^=1<<i;step(e+1);A[i]^=1<<j;A[j]^=1<<i;}
    return;
  }
  counts[0]++;
  const c=A.map(pop),haz=c.some((v,i)=>v===4&&c.filter((w,j)=>w===2&&(A[i]>>j&1)).length<=1);
  if(haz)counts[1]++;
  let needed=Infinity;
  for(const w of J){
   let K=0,I=0,M=0,Hwing=0,bonus=0;
   for(let i=0;i<12;i++){if(w>>i&1){
     K+=pop(a[i]&(active^w));const iw=pop(a[i]&(((F>>i&1)?F&~A[i]:0)|~active));I+=iw;
     const hh=d[i]+iw+(!(F>>i&1)?1:0); Hwing+=hh; if(hh>9)return; bonus+=bonusAt[hh];
   }else if(active>>i&1) M+=4-d[i]+pop(a[i]&F&~A[i]&~w)*((F>>i&1)?1:0);}
   for(let dd=delta;dd<needed&&dd<=35;dd++){
    const H=Math.max(Hwing,5*p-33+K+M+2*I+dd),E=Math.floor((1166-7*k-H)/2);
    if(17*k+7*H+bonus>33*E-15794){needed=dd;break;}
   }
   if(needed<=delta)return;
  }
  if(!badColorability(A,F))return;
  record(A,needed); countTail();
  function countTail(){counts[2]++;if(haz)counts[3]++;}
 }
 step(0);
 return counts;
}


const pos=x=>Array.from({length:12},(_,i)=>i).filter(i=>x>>i&1);

function compact(A,F){return pos(F).map(u=>pos(F).reduce((m,v,i)=>m|((A[u]>>v&1)<<i),0));}
const todo=[8,9,10,11,12];let tableau={};
for(const f of todo){
 if(!Number.isSafeInteger(f))continue;
 const types=[];
 let raw=0, counts=[0,0,0,0];
 const base=6-2*(f-8);
 const hazardCount=new Map();
 for(let n=f;n<=12;n++)for(const word of G[n]){
  const a=word.concat(Array(12-n).fill(0)),d=a.map(pop);
  if(d.slice(0,n).some(x=>x===0))continue;
  for(const F of masks(n,f)){
   if(a.some((v,i)=>(F>>i&1)&&pop(v&F)<2))continue;
   const rest=4095^F;
   for(let X=rest;;X=(X-1)&rest){
    const out=process(a,F,X,base,(A,t)=>{
     const L=compact(A,F), [key,c]=colors(L), lp=L.map(pop),hz=lp.some((v,i)=>v===4&&lp.filter((x,j)=>x===2&&(L[i]>>j&1)).length<2);
     const e=types.find(pair=>pair.key===key&&equivalent(L,pair.L,c,pair.c));
     if(e)e.t=Math.max(e.t,t);else types.push({L,c,key,t,hz});
     if(hz)hazardCount.set(t,(hazardCount.get(t)||0)+1);
    });
    if(out){raw++;out.forEach((x,i)=>counts[i]+=x);}
    if(!X)break;
   }
  }
 }
 const catalogue=types.map(x=>x.L); tableau[f]=catalogue; const S={};for(const L of catalogue){const d=L.map(pop),k=d.filter(x=>x===4).length+','+d.filter(x=>x===2).length;S[k]=(S[k]||0)+1;} console.log('F-link types at degree',f,catalogue.length,JSON.stringify(S));
}




const ord=tableau[8], exc=tableau[9];
assert.deepEqual(Object.values(tableau).map(A=>A.length),[7,4,19,61,86]);
assert.equal(exc.length,4);
const EF=[9,9,9,9,9,9], ne=EF.length;
const slots=(A,d)=>A.map((x,i)=>pop(x)===d?i:-1).filter(i=>i>=0);
const key=(A)=>[slots(A,4).length,slots(A,2).length].join(',');
const subset=(xs)=>xs.reduce((m,j)=>m|1<<j,0);
const edges=(A,V)=>V.reduce((s,j)=>s+pop(A[j]&subset(V)),0)/2;
assert.deepEqual(ord.map(key).sort(),['0,0','0,2','0,4','0,4','2,2','2,4','2,6']);
for(const A of ord) {
 const H=slots(A,4), L=slots(A,2);
 if(H.length) {
  assert.equal(H.length,2);assert.equal(edges(A,H),0);
  const [h,i]=H, T=A[h]&A[i];
  assert.equal(pop(T),2);assert(pos(T).every(j=>L.includes(j)));
  assert.equal(pop(A[h]|A[i]),6);
  if(L.length===6) {
   const N=L.filter(i=>!(T>>i&1));
   assert.equal(edges(A,N),2);
   assert(N.every(i=>pop(A[i]&subset(N))===1));
  }
  if(L.length===4) {
   const N=L.filter(i=>!(T>>i&1));
   assert.equal(A[N[0]]&A[N[1]],0);
   assert(N.every(i=>pop(A[i]&subset(H))===1));
  }
 }
 for (const i of L) for(const j of L) if(i<j&&A[i]===A[j])assert.equal(A[i]&subset(H),A[i]);
 for (const i of L) for(const j of L) for(const k of L) if (i<j&&j<k&&new Set([A[i],A[j],A[k]]).size===3)assert.notEqual(pop(A[i]|A[j]|A[k]),3);
 if(key(A)==='0,2') {
  assert.equal(edges(A,L),0);
  const [i,j]=L;
  assert.equal(A[i]&A[j],0);
  assert(pos(A[i]).every(u=>pop(A[u]&A[j])===1));assert(pos(A[j]).every(u=>pop(A[u]&A[i])===1));
 }
 if(key(A)==='0,4') {
  assert([0,2].includes(edges(A,L)));
  assert(L.every(i=>pop(A[i]&subset(L))<=1));
  assert.equal(edges(A,slots(A,3)),edges(A,L)+2);
 }
}
assert.equal(Math.max(...exc.map(A=>slots(A,4).length)),3);
assert(exc.every(A=>edges(A,slots(A,4))===0));


const wide=x=>{let xs=[];for(;x;x&=x-1)xs.push(31-Math.clz32(x&-x));return xs;};
const choose=[...new Set(EF)].map(f=>tableau[f]).concat([ord]);
let high=[];
let stats={n:0,max:0,cap:0,complete:0},fixed=0,special=ne,goal=29,lowCount=10;
const ORD=new Map(choose.flat().map(W=>[W,W.map(pop)]));
function autos(W){
 const X=[];function rec(P,u){
  let i=P.length;if(i===W.length){X.push(P.slice());return;}
  for(let j=0;j<W.length;j++)if(!(u>>j&1)&&P.every((k,h)=>(W[i]>>h&1)===(W[j]>>k&1))){
   P.push(j);rec(P,u|1<<j);P.pop();
  }
 }rec([],0);return X;
}
const AUT=new Map(choose.flat().map(W=>[W,autos(W)]));
const deg=i=>i<special?EF[i]:8;
let want=[],Csets=[],Psets=[];
const isH=(i,j)=>((high[i]||0)>>j)&1;
let lookahead=true;
const fitCache=new Map();
function chartFits(A,N,L,i,WList){
 const K=wide(A[i]).sort((u,v)=>pop((A[v]|N[v])&A[i])-pop((A[u]|N[u])&A[i]));
 const type=K.map(v=>isH(i,v)?4:L[i]>>v&1?2:3);
 const req=K.map((v,k)=>K.map(u=>A[v]>>u&1?1:N[v]>>u&1?0:-1));
 const safeKey=(i<special?EF[i]:8)+'|'+pop(high[i]||0)+'|'+pop(L[i])+'|'+type.join('')+'|'+req.map(a=>a.map(x=>x+1).join('')).join('.');
 if(fitCache.has(safeKey))return fitCache.get(safeKey);
 for(const W of WList){
  const d=ORD.get(W), ass=Array(K.length).fill(-1);
  const poss=K.map((_,t)=>d.reduce((b,x,j)=>b|(x===type[t]?1<<j:0),0));
  function go(dep,used){
   if(dep===K.length)return true;
   let best=-1,bits=0,n=Infinity;
   for(let i=0;i<K.length;i++)if(ass[i]<0){
    let S=poss[i]&~used;
    for(let j=0;j<K.length;j++)if(ass[j]>=0&&req[i][j]>=0)S&=req[i][j]?W[ass[j]]:~W[ass[j]];
    const k=pop(S);if(!k)return false;
    if(k<n){best=i;bits=S;n=k;if(n===1)break;}
   }
   for(const j of wide(bits)){ass[best]=j;if(go(dep+1,used|1<<j))return true;ass[best]=-1;}
   return false;
  }
  if(go(0,0)){fitCache.set(safeKey,true);return true;}
 }
 fitCache.set(safeKey,false);return false;
}
function rec(A,N,L,M,C,mode){
 stats.n++;const n=A.length,all=(1<<n)-1;
 stats.max=Math.max(stats.max,n);
 
 function edge(i,j,z){
  const p=1<<i,q=1<<j;
  if(z){
   if(N[i]&q)return -1;
   if(A[i]&q)return 0;
   if((C&(p|q))||pop(A[i])>=deg(i)||pop(A[j])>=deg(j))return -1;
   A[i]|=q;A[j]|=p;return 1;
  }else{
   if(A[i]&q)return -1;
   if(N[i]&q)return 0;
   N[i]|=q;N[j]|=p;return 1;
  }
 }
 let changed=1;
 while(changed){
  changed=0;
  if(L.reduce((s,x)=>s+pop(x),0)>2*lowCount)return null;
  for(let i=0;i<n;i++){
   const p=pop(A[i]);if(p>deg(i))return null;
   if(p===deg(i))for(const j of wide(all&~(A[i]|N[i]))){const z=edge(i,j,0);if(z<0)return null;changed+=z;}
  }
  for(let i=0;i<n;i++)for(const j of wide(A[i]&~((1<<(i+1))-1))){
   const common=A[i]&A[j], k=pop(common), isL=L[i]>>j&1, ex=isH(i,j)?4:isL?2:3;
   const exact=lookahead||isH(i,j)||isL||(M[i]>>j&1);
   if(k>ex||wide(common).some(v=>A[v]&common))return null;
   if(lookahead&&fast){
    const a=pop(A[i]&~(A[j]|N[j])),b=pop(A[j]&~(A[i]|N[i]));
    const di=deg(i)-pop(A[i]),dj=deg(j)-pop(A[j]);
    if(ex-k>di+Math.min(a,dj)||ex-k>dj+Math.min(b,di))return null;
   }
   if(k===3&&!exact){M[i]|=1<<j;M[j]|=1<<i;}
   const poss=all&~(N[i]|N[j]),sealed=(C>>i&1)||(C>>j&1)||pop(A[i])===deg(i)||pop(A[j])===deg(j);
   if(sealed&&pop(poss)<(exact?ex:2))return null;
   if(k===ex){
    for(const a of wide(A[i]&poss&~A[j])){const z=edge(j,a,0);if(z<0)return null;changed+=z;}
    for(const a of wide(A[j]&poss&~A[i])){const z=edge(i,a,0);if(z<0)return null;changed+=z;}
   }else if(mode===0&&sealed&&pop(poss)===(exact?ex:2)){
    for(const a of wide(poss)){let z=edge(i,a,1);if(z<0)return null;changed+=z;z=edge(j,a,1);if(z<0)return null;changed+=z;}
   }
  }
 }
 if(lookahead){
  for(const i of Array.from({length:special},(_,z)=>mode?special-1-z:z))if(!(C>>i&1)&&pop(A[i])>=5&&!chartFits(A,N,L,i,Csets[i]))return null;
  if(fast)for(let i=special;i<n;i++)if(!(C>>i&1)&&pop(A[i])>=4){
   if(!chartFits(A,N,L,i,Psets[i]||[ord.find(W=>key(W)==='0,0')]))return null;
  }
 }
 const open=wide(all&~C).sort((i,j)=>pop(A[j])-pop(A[i])||deg(j)-deg(i)||i-j);
 if(!open.length){
  stats.complete++;
  if(n!==goal||!want.includes(L.reduce((s,x)=>s+pop(x),0)/2))return null;
  if(A.some((a,i)=>pop(a)!==deg(i)||wide(a).some(j=>pop(a&A[j])!==(isH(i,j)?4:L[i]>>j&1?2:3))))return null;
  return {A,L};
 }
 const i=open[0],K=wide(A[i]).sort((v,w)=>pop((A[w]|N[w])&A[i])-pop((A[v]|N[v])&A[i])), U=wide(all&~(A[i]|N[i]|C));
 for(const W of (i<special?Csets[i]:Psets[i]||[ord.find(W=>key(W)==='0,0')])){
  const Wd=ORD.get(W),per=AUT.get(W), m=(1<<W.length)-1, x=Array(W.length).fill(-1),seq=[];
  function fit(v,t){
   if(Wd[t]===4)return !!isH(i,v);
   if(isH(i,v))return false;
   if(lookahead?(Wd[t]===2)!==!!(L[i]>>v&1):Wd[t]===2&&(M[i]>>v&1)||Wd[t]===3&&(L[i]>>v&1))return false;
   return true;
  }
  function adj(u,v,z){
   if(u>=n||v>=n){const w=u<n?u:v;return !z||w>=n||!(C>>w&1)&&pop(A[w])<deg(w);}
   if(!z)return !(A[u]>>v&1);
   return !(N[u]>>v&1)&&((A[u]>>v&1)||!(C>>u&1)&&!(C>>v&1)&&pop(A[u])<deg(u)&&pop(A[v])<deg(v));
  }
  function fill(todo,k,newc,u){
   if(k===todo.length){
    const a=[...A,...Array(newc).fill(0)], b=[...N,...Array(newc).fill(0)];
    const l=[...L,...Array(newc).fill(0)], w=[...M,...Array(newc).fill(0)];
    const nn=n+newc, mask=(1<<nn)-1, extra=mask^all;
    for(const t of wide(C))b[t]|=extra;
    for(let t=n;t<nn;t++)b[t]=C|1<<t;
    function set(v,h,vv){if(vv){if(b[v]>>h&1)return false;a[v]|=1<<h;a[h]|=1<<v;return pop(a[v])<=deg(v)&&pop(a[h])<=deg(h);}
     if(a[v]>>h&1)return false;b[v]|=1<<h;b[h]|=1<<v;return true;}
    for(let t=0;t<W.length;t++){
     const v=x[t];if(!set(i,v,1))return null;
     if(Wd[t]===2){l[i]|=1<<v;l[v]|=1<<i;}
     if(Wd[t]===3){w[i]|=1<<v;w[v]|=1<<i;}
     for(let q=t+1;q<W.length;q++)if(!set(v,x[q],W[t]>>q&1))return null;
    }
    for(const q of wide(mask&~a[i]))if(!set(i,q,0))return null;
    return rec(a,b,l,w,C|1<<i,mode);
   }
   const t=todo[k],vals=U.filter(v=>!(u>>v&1));
   if(n+newc<goal)vals.push(n+newc);else stats.cap++;
   for(const v of vals)if(fit(v,t)&&x.every((w,s)=>w<0||adj(v,w,W[t]>>s&1))){
    x[t]=v;const z=fill(todo,k+1,newc+Number(v>=n),u|1<<v);x[t]=-1;if(z)return z;
   }
   return null;
  }
  function place(k,u){
   if(k===K.length){
    if(per.some(p=>{for(const t of seq){if(p[t]!==t)return p[t]<t;}return false;}))return null;
    const todo=wide(m^u).sort((s,t)=>pop(W[t]&u)-pop(W[s]&u));
    return fill(todo,0,0,0);
   }
   const v=K[k];for(const t of wide(m^u))if(fit(v,t)&&x.every((w,s)=>w<0||adj(v,w,W[t]>>s&1))){
    seq[k]=t;x[t]=v;const z=place(k+1,u|1<<t);seq.length=k;x[t]=-1;if(z)return z;
   }
   return null;
  }
  const z=place(0,0);if(z)return z;
 }
 return null;
}







const env=require('node:process').env;
const r9=Number(env.R9??4);let fast=false,inc=false,patternMode=false,mergePackets=false,dualChecks=0;
const fullDual=new Set([1,3,7,36,37,44,45,60,102,106]);
const noInc=new Set([1,3,7,36]);
const noPat=new Set([]);
const fastR2=new Set([956,1880,1884,2012,4060]);
assert([0,2,4].includes(r9));
const pairList=[];
for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)pairList.push([i,j]);
const ix=(a,b)=>pairList.findIndex(([x,y])=>x===Math.min(a,b)&&y===Math.max(a,b));
const perms=autos(Array(6).fill(0)),permMask=perms.map(p=>pairList.map(([a,b])=>ix(p[a],p[b])));
assert.equal(perms.length,720);
function edge(A,i,j){assert.notEqual(i,j);A[i]|=1<<j;A[j]|=1<<i;}
const allAtlas=new Map();
for(const f of [8,9])for(const W of tableau[f]){
 const t=f+'|'+key(W);if(!allAtlas.has(t))allAtlas.set(t,[]);allAtlas.get(t).push(W);
}
for(const W of exc){
 const h=slots(W,4),l=slots(W,2);
 if(h.length===2){
  const own=l.filter(j=>(W[h[0]]&W[h[1]])>>j&1);
  assert.equal(own.length,l.length===1?1:2);
  assert(l.filter(i=>!own.includes(i)).every(i=>!(W[i]&subset(h))));
 }
}
for(const W of ord){
 const H=slots(W,4),L=slots(W,2);
 if(H.length===2){const own=W[H[0]]&W[H[1]];
  assert(L.filter(i=>!(own>>i&1)).every(i=>W[i]&subset(H)));
 }else for(const a of L)for(const b of L)if(a<b)assert.notEqual(W[a],W[b]);
}
function orbitMask(w){
 let best=w;const stab=[];
 for(let u=0;u<perms.length;u++){
  const p=permMask[u],m=p.reduce((b,j,i)=>b|((w>>j&1)<<i),0);
  if(m<best)best=m;
  if(m===w)stab.push(u);
 }
 return [best,stab];
}
function hasK23(A){
 for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)if(pop(A[i]&A[j])>=3)return true;
 return false;
}
function hasMid(W,k){
 const M=slots(W,3);
 if(k===2)return M.some((i,a)=>M.slice(a+1).some(j=>!(W[i]>>j&1)&&pop(W[i]&W[j]&subset(M))>=3));
 return M.some(i=>wide(W[i]&subset(M)).some((j,p,R)=>R.slice(p+1).some((l,q,S)=>!(W[j]>>l&1)&&S.slice(q+1).some(m=>!(W[j]>>m&1)&&!(W[l]>>m&1)))));
}
assert(ord.every(W=>!hasMid(W,2)));
assert(ord.filter(W=>slots(W,4).length===2).every(W=>!hasMid(W,1)));
assert(exc.filter(W=>key(W)==='3,0').every(W=>!hasMid(W,2)&&!hasMid(W,1)));
function maskTable(){
 const masks=[];
 for(let w=0;w<1<<15;w++){
  const A=Array(6).fill(0),x=pop(w);
  if(x<Math.max(1,r9)||x>9)continue;
  pairList.forEach(([a,b],i)=>{if(w>>i&1)edge(A,a,b);});
  if(A.some(a=>pop(a)>3||wide(a).some(j=>A[j]&a)))continue;
  if(r9===0&&hasK23(A))continue;
  const [best,aut]=orbitMask(w);
  if(w===best)masks.push({A,w,aut});
 }
 return masks;
}
function multisetCycles(left,min,p,emit){
 emit(p);
 for(let d=min;d<=left;d++)multisetCycles(left-d,d,p.concat(d),emit);
}
function scan({A:initial,w,aut},emit){
 const x=pop(w),qtotal=18-r9-2*x, umax=9-3*r9/2;
 if(qtotal<0)return 0;
 const non=pairList.flatMap((_,i)=>!(w>>i&1)?[i]:[]),n=Array(15).fill(0),hd=initial.map(pop);
 const known=new Set();let num=0;
 function tryP(t,P){
  if(P>qtotal/2||P>umax)return;
  if(t<non.length){
   const k=non[t],[a,b]=pairList[k],cap=Math.min(3-hd[a],3-hd[b],qtotal/2-P,umax-P);
   for(let z=0;z<=cap;z++){n[k]=z;hd[a]+=z;hd[b]+=z;tryP(t+1,P+z);hd[a]-=z;hd[b]-=z;}
   return;
  }
  const q=qtotal-2*P;
  if(P+q>umax||hd.reduce((s,k)=>s+Math.max(0,2-k),0)>q)return;
  function paths(Rleft,p){
   if(p.length<q/2){for(let z=p.at(-1)||0;z<=Rleft;z++)paths(Rleft-z,p.concat(z));return;}
   function fill(m){
    if(hd.reduce((s,k)=>s+Math.max(0,2-k),0)>q-m.length)return;
    if(m.length===q){
     if(hd.some(h=>h<2)||hd.filter(h=>h===2).length!==r9)return;
     multisetCycles(Rleft,4,[],cyc=>{
      // E automorphisms act on P-pair counts and Q-path endpoint names.
      let best=null;
      for(const k of aut){
       const p1=perms[k],pn=Array(15);permMask[k].forEach((j,i)=>{pn[j]=n[i];});
       const paths=p.map((z,j)=>{
        const a=p1[m[2*j]],b=p1[m[2*j+1]];
        return [z,Math.min(a,b),Math.max(a,b)].join(',');
       }).sort().join(';');
       const sig=pn.join('')+'|'+paths+'|'+cyc.join(',');
       if(best===null||sig<best)best=sig;
      }
      if(known.has(best))return;known.add(best);num++;
      emit({initial,n:n.slice(),p,m:m.slice(),cyc});
     });
     return;
    }
    const j=m.length>>1;
    for(let h=0;h<6;h++){
     if(hd[h]===3||m.length%2&&h<m.at(-1)||m.length%2&&!p[j]&&h===m.at(-1))continue;
     if(m.length%2&&j&&p[j]===p[j-1]&&6*m.at(-1)+h<6*m.at(-3)+m.at(-2))continue;
     hd[h]++;fill(m.concat(h));hd[h]--;
    }
   }
   fill([]);
  }
  paths(umax-P-q,[]);
 }
 tryP(0,0);return num;
}
const popEdge=A=>A.reduce((s,m)=>s+pop(m),0)/2;
function subgroup(m){const a=[];for(let s=m;;s=(s-1)&m){a.push(s);if(!s)return a;}}
const shapeCache=new Map();
let packetMode=0, seen=new Map(), hist={skeletonRoles:0,rawWords:0};
function gen({initial,n,p,m,cyc}){
 const H=initial.slice(), N=H.map((_,i)=>1<<i);
 function newv(){const i=H.length;H.push(0);N.push(1<<i);return i;}
 for(let k=0;k<15;k++)if(n[k]){
  const [a,b]=pairList[k];edge(N,a,b);
  for(let j=0;j<n[k];j++){const z=newv();edge(H,z,a);edge(H,z,b);}
 }
 for(let k=0;k<p.length;k++){
  const V=Array.from({length:p[k]+2},()=>newv());
  edge(H,V[0],m[2*k]);edge(H,V.at(-1),m[2*k+1]);
  for(let j=1;j<V.length;j++)edge(H,V[j-1],V[j]);
 }
 for(const d of cyc){const V=Array.from({length:d},()=>newv());for(let j=0;j<d;j++)edge(H,V[j],V[(j+1)%d]);}
 for(let i=0;i<H.length;i++){
  const z=wide(H[i]);for(let j=0;j<z.length;j++)for(let k=j+1;k<z.length;k++)edge(N,z[j],z[k]);
 }
 if(N.some((a,i)=>a&H[i]))return;
 const f=H.length, cH=popEdge(H), S9=wide(H.slice(0,6).reduce((m,a,i)=>m|(pop(a)===2?1<<i:0),0));
 assert.equal(S9.length,r9);assert(f<=15);
 for(let z=0;z<1<<S9.length;z++){
  const d=Array.from({length:f},(_,i)=>i<6?0:2);
  for(let j=0;j<S9.length;j++)d[S9[j]]=1+(z>>j&1);
  const B=d.reduce((a,b)=>a+b,0);
  if(B>cH)continue;
  hist.skeletonRoles++;
  const src=d.flatMap((b,i)=>b?[i]:[]), C=src.map(i=>d[i]);
  assert(src.length<=9);
  function available(i){
   if(i>=6||fast&&i>=0&&!d[i])return 0; // Named ordinary sources and fixed h3 exceptions cannot receive.
   return src.reduce((q,u,j)=>{
    if(i>=0&&((N[i]|H[i])>>u&1||H[u]&N[i]||H[u]>>i&1))return q;
    return q|1<<j;
   },0);
  }
  function packet(i,z,s,collect=false){
   const bad=collect?[]:false, found=new Map();
   const actual=i>=0, ht=actual?pop(H[i]):0, low=(actual?d[i]:0)+pop(z)+s;
   if(i>=0&&i<6&&low!==(ht===3?0:d[i]===1?1:3))return bad;
   const charts=allAtlas.get((i>=0&&i<6?9:8)+'|'+ht+','+low)||[];
   if(!charts.length)return bad;
   let W=actual?H[i]:0,need=new Map();
   for(const j of wide(z)){const u=src[j];need.set(u,H[u]);W|=1<<u|H[u];}
   if(actual&&(W&N[i]))return bad;
   if(pop(W)>(i>=0&&i<6?9:8))return bad;
   const X=wide(W),has=[];
   for(const a of X){
    const vals=new Map();
    for(const b of X)if(a!==b){
     let v=H[a]>>b&1?1:N[a]>>b&1?0:-1;
     for(const [u,k] of [[a,b],[b,a]])if(need.has(u)){
      const p=need.get(u)>>k&1;if(v>=0&&p!==v)return bad;v=p;
     }
     vals.set(b,v);
    }
    has.push(vals);
   }
   let cacheKey;
   if(collect){
    cacheKey=packetMode+'|'+low+'|'+X.map(j=>j<6?j:need.has(j)?'l':'w').join('')+'|'+X.map((_,a)=>X.slice(a+1).map(b=>has[a].get(b)+1).join('')).join('.');
    if(shapeCache.has(cacheKey))return shapeCache.get(cacheKey);
   }
   for(const G of charts){
    const gd=G.map(pop),hi=actual?H[i]:0,Y=X.map((j,k)=>[j,k]).sort((a,b)=>packetMode?
      b[0]-a[0]:Number(!!(hi>>b[0]&1))-Number(!!(hi>>a[0]&1))||Number(need.has(b[0]))-Number(need.has(a[0])));
    const maps=[],full=(1<<G.length)-1;
    function fit(k,u){
     if(k===Y.length){
      if(i>=0&&i<6&&d[i]&&z&&packetMode){
       const hc=wide(hi).map(j=>maps[Y.findIndex(a=>a[0]===j)]);
       if(wide(z).some(j=>hc.some(v=>G[v]>>maps[Y.findIndex(a=>a[0]===src[j])]&1)))return false;
      }
      if(collect){
       let P=0,N=0;
       for(let a=0;a<Y.length;a++)for(let b=a+1;b<Y.length;b++)if(Y[a][0]<6&&Y[b][0]<6){
        const c=1<<ix(Y[a][0],Y[b][0]);
        if(G[maps[a]]>>maps[b]&1)P|=c;else N|=c;
       }
       found.set(P+32768*N,[P,N]);return false;
      }
      return true;
     }
     const [j,t]=Y[k],isHi=hi>>j&1;
     for(const v of wide(full^u))if((isHi?gd[v]===4:need.has(j)?gd[v]===2:collect&&j<6?gd[v]===3:gd[v]<4)&&
       (packetMode||i<0||i>=6||!d[i]||!need.has(j)||maps.every((r,x)=>!(hi>>Y[x][0]&1)||!(G[r]>>v&1)))&&
       maps.every((q,x)=>has[t].get(Y[x][0])<0||(G[v]>>q&1)===has[t].get(Y[x][0]))){
      maps.push(v);if(fit(k+1,u|1<<v))return true;maps.pop();
     }
     return false;
    }
    if(fit(0,0))return true;
   }
   if(!collect)return false;
   const out=[...found.values()].sort(([x,y],[u,v])=>x-u||y-v);
   if(shapeCache.size<250000)shapeCache.set(cacheKey,out);
   return out;
  }
  function verifiedPacket(i,w,t,collect=false){
   if(!mergePackets)return packet(i,w,t,collect);
   const old=packetMode;
   packetMode=0;const a=packet(i,w,t,collect);
   packetMode=1;const b=packet(i,w,t,collect);
   packetMode=old;
   if(collect){assert.equal(a.length,b.length);for(let j=0;j<a.length;j++){assert.equal(a[j][0],b[j][0]);assert.equal(a[j][1],b[j][1]);}}
   else assert.equal(a,b);
   dualChecks++;return a;
  }
  const memoPacket=new Map();
  function admit(i,w,t){
   if(!fast)return verifiedPacket(i,w,t);
   const a=(i+1)*8192+w*16+t;
   if(!memoPacket.has(a))memoPacket.set(a,verifiedPacket(i,w,t));
   return memoPacket.get(a);
  }
  for(let sp=cH-B;sp>=0;sp-=3){
   const table=Array.from({length:f},(_,i)=>{
    const V=[];for(const w of subgroup(available(i)))for(let h=0;h<=sp;h++)if(admit(i,w,h))V.push([w,h]);return V;
   });
   if(table.some(a=>!a.length))continue;
   const F=[];for(const w of subgroup(available(-1)))if(w)for(let t=0;t<=sp;t++){
    if(patternMode){
     const a=w*16+t;if(!memoPacket.has(a))memoPacket.set(a,verifiedPacket(-1,w,t,true));
     const shapes=memoPacket.get(a);if(shapes.length)F.push([w,t,shapes]);
    }else if(admit(-1,w,t))F.push([w,t,[[0,0]]]);
   }
   const O=Array.from({length:f},(_,i)=>i).sort((a,b)=>table[a].length-table[b].length),P=Array(f).fill(null);
   const slack=H.map((h,i)=>(i<6?9:8)-pop(h));
   const footprint=F.map(([mask])=>wide(mask).reduce((a,j)=>a|1<<src[j]|H[src[j]],0));
   const partialA=H.slice(),partialN=N.slice(),partialL=H.map(()=>0);
   const already=src.map(()=>[]);
   let eP=0,eN=0;
   pairList.forEach(([a,b],k)=>{if(H[a]>>b&1)eP|=1<<k;if(N[a]>>b&1)eN|=1<<k;});
   function setE(V,mask,up){
    for(const k of wide(mask)){
     const [a,b]=pairList[k];if(up)edge(V,a,b);else{V[a]^=1<<b;V[b]^=1<<a;}
    }
   }
   function pushPartial(mask,name,x){
    partialA.push(mask);partialN.push(1<<name);partialL.push(0);
    for(const i of wide(mask))partialA[i]|=1<<name;
    for(const i of wide(x)){
     if(already[i].length)edge(partialN,already[i][0],name);
     already[i].push(name);
    }
    high=H;special=6;
    return wide(mask&63).every(i=>pop(partialA[i])<=9&&
      (pop(partialA[i])<5||chartFits(partialA,partialN,partialL,i,allAtlas.get('9|3,0'))));
   }
   function popPartial(mask,name,x){
    for(const i of wide(mask))partialA[i]^=1<<name;
    for(const i of wide(x)){
     already[i].pop();
     if(already[i].length)partialN[already[i][0]]&=~(1<<name);
    }
    partialA.pop();partialN.pop();partialL.pop();
   }
   const residual=()=>C.reduce((q,c,i)=>q|(c>0?1<<i:0),0);
   const consume=(w,d)=>{for(const j of wide(w))C[j]+=d;};
   function named(k,left){
    if(k===f){fresh([],left,-1);return;}
    const i=O[k],m=residual();
    for(const [w,l] of table[i])if(!(w&~m)&&l<=left){P[i]=[w,l];consume(w,-1);named(k+1,left-l);consume(w,1);}
   }
   function fresh(Pend,left,prev){
    const m=residual();
    if(!m){
     if(left%2)return;
     for(let c=0;c<=Math.floor(left/4);c++)emit(P.concat(Pend,Array(c).fill([0,4]),Array(left/2-2*c).fill([0,2])));
     return;
    }
    const p=m&-m;
    for(let k=Math.max(0,prev);k<F.length;k++){
     const [w,l,shapes]=F[k];if(!(w&p)||w&~m||l>left)continue;
     const room=inc?wide(footprint[k]):[];
     if(room.some(i=>slack[i]===0))continue;
     const name=f+Pend.length;
     for(const [E0,E1] of shapes){
      if(E0&eN||E1&eP)continue;
      const extra0=E0&~eP,extra1=E1&~eN;
      eP|=extra0;eN|=extra1;setE(partialA,extra0,true);setE(partialN,extra1,true);
      const pass=!inc||pushPartial(footprint[k],name,w);
      if(pass){
       for(const i of room)slack[i]--;
       consume(w,-1);Pend.push([w,l]);fresh(Pend,left-l,residual()&p?k:-1);Pend.pop();consume(w,1);
       for(const i of room)slack[i]++;
      }
      if(inc)popPartial(footprint[k],name,w);
      eP^=extra0;eN^=extra1;setE(partialA,extra0,false);setE(partialN,extra1,false);
     }
    }
   }
   function emit(R){
    const ff=R.length;
    if(ff>29)return;
    const ha=H.concat(Array(ff-f).fill(0)),a=ha.slice(),l=ha.map(()=>0),
     b=N.concat(Array.from({length:ff-f},(_,i)=>1<<(i+f)));
    if(patternMode){setE(a,eP,true);setE(b,eN,true);}
    const dst=src.map(()=>[]);
    for(let i=0;i<ff;i++)for(const k of wide(R[i][0])){
     const u=src[k];if(i===u||(ha[u]|l[u]|b[u])>>i&1)return;
     edge(a,u,i);edge(l,u,i);dst[k].push(i);
     for(const v of wide(H[u]))edge(a,i,v);
    }
    for(const V of dst)if(V.length===2)edge(b,V[0],V[1]);
    assert(dst.every((V,k)=>V.length===d[src[k]]));
    if(b.some((v,i)=>v&a[i])||a.some((v,i)=>pop(v)>(i<6?9:8)))return;
    const rr=R.map(q=>q[1]),T=rr.map((v,i)=>allAtlas.get((i<6?9:8)+'|'+pop(ha[i])+','+(pop(l[i])+v)));
    if(T.some(t=>!t?.length))return;
    if(fast){
     high=ha;special=6;
     for(let i=0;i<ff;i++)if(rr[i]===0&&pop(a[i])>=4&&!chartFits(a,b,l,i,T[i]))return;
    }
    const mid=ha.map(()=>0);
    function graph(min){
     const i=rr.findIndex(x=>x>0);
     if(i<0){
      if(fast){
       for(let j=0;j<ff;j++)for(const k of wide(a[j]&~((1<<(j+1))-1))){
        const e=ha[j]>>k&1?4:l[j]>>k&1?2:3;
        if(pop(a[j]&a[k])>e)return;
       }
       for(let j=0;j<ff;j++)if(pop(a[j])>=5&&!chartFits(a,b,l,j,T[j]))return;
      }
      hist.rawWords++;
      const key=[...a,...b,...ha,...l].join(',');
      if(!seen.has(key))seen.set(key,{A:a.slice(),N:b.slice(),H:ha,L:l.slice(),M:mid,T});
      return;
     }
     for(let j=Math.max(i+1,min);j<ff;j++)if(rr[j]&&!((ha[i]|l[i]|b[i])>>j&1)){
      const old=a[i]>>j&1;
      if(!old&&(pop(a[i])===(i<6?9:8)||pop(a[j])===(j<6?9:8)))continue;
      rr[i]--;rr[j]--;edge(a,i,j);edge(l,i,j);graph(rr[i]?j+1:0);
      rr[i]++;rr[j]++;l[i]^=1<<j;l[j]^=1<<i;
      if(!old){a[i]^=1<<j;a[j]^=1<<i;}
     }
    }
    graph(0);
   }
   named(0,2*sp);
  }
 }
}
function isoReps(seeds){
 const buckets=new Map(),out=[];
 for(const z of seeds){
  const n=z.A.length;
  const W=[z.A,z.N,z.H,z.L,z.M],base=Array.from({length:n},(_,v)=>v<ne?EF[v]:0);
  let c=base;
  for(;;){
   const words=c.map((k,v)=>[k,...W.map(T=>wide(T[v]).map(w=>c[w]).sort((a,b)=>a-b).join(','))].join('/'));
   const vals=[...new Set(words)].sort();const next=words.map(w=>vals.indexOf(w));
   if(new Set(c).size===vals.length){
    const k=vals.join(';')+'#'+next.slice().sort((a,b)=>a-b).join(',');
    const B=buckets.get(k)||[];if(!buckets.has(k))buckets.set(k,B);
    let duplicate=false;
    for(const [q,cc] of B){
     if(q.A.length!==n)continue;
     const V=[q.A,q.N,q.H,q.L,q.M], order=[...Array(n).keys()].sort((a,b)=>Number(b<ne)-Number(a<ne)||pop(z.A[b])-pop(z.A[a]));
     const P=[];
     function go(i,used){
      if(i===n)return true;
      const a=order[i];
      for(let b=0;b<n;b++){
       if((used>>b&1)||next[a]!==cc[b]||(a<ne?EF[a]:8)!==(b<ne?EF[b]:8))continue;
       if(P.some((t,j)=>W.some((row,h)=>(row[a]>>order[j]&1)!==(V[h][b]>>t&1))))continue;
       P.push(b);if(go(i+1,used|1<<b))return true;P.pop();
      }
      return false;
     }
     if(go(0,0)){duplicate=true;break;}
    }
    if(!duplicate){B.push([z,next]);out.push(z);}
    break;
   }
   c=next;
  }
 }
 return out;
}
const MS=maskTable();
console.log('six9 r',r9,'high-mask orbits',MS.length);
for(const E of MS){
 if(env.MASK!==undefined&&Number(env.MASK)!==E.w||env.SKIP?.split(',').includes(String(E.w)))continue;
 fast=r9===0||r9===2&&fastR2.has(E.w);inc=r9===0&&!noInc.has(E.w);patternMode=inc&&!noPat.has(E.w);mergePackets=r9===0&&!fullDual.has(E.w);dualChecks=0;shapeCache.clear();fitCache.clear();
 let exact;
 const name=E.w, modes=env.ONE?[0]:[0,1];
 for(const o of mergePackets?[0]:modes){
  hist={skeletonRoles:0,rawWords:0};seen=new Map();packetMode=o;
  const k=scan(E,env.NOGEN?()=>{}:gen), words=[...seen.keys()].sort();
  if(o===0)exact=words;else assert.deepEqual(words,exact);
  for(const p of mergePackets?modes:[o])console.log('mask',name,'packet',p,'skeletons',k,JSON.stringify(hist),'unique',words.length,
   'sha256',require('node:crypto').createHash('sha256').update(words.join('\n')).digest('hex'));
 }
 if(mergePackets)console.log('mask',name,'verified equivalent local packet queries',dualChecks);
 if(env.NOREC)continue;
 const reps=isoReps([...seen.values()]);
 console.log('mask',name,'isomorphism representatives',reps.length);
 fitCache.clear();
 for(const mode of modes){
  const agg={nodes:0,max:0,cap:0,closed:0};
  for(const z of reps){
   high=z.H;fixed=z.A.length;special=6;goal=29;lowCount=popEdge(z.L);want=[lowCount];Csets=z.T.slice(0,6);Psets=z.T;
   stats={n:0,max:0,cap:0,complete:0};
   const v=rec(z.A.slice(),z.N.slice(),z.L.slice(),z.M.slice(),0,mode);
   if(v)throw Error('candidate: '+JSON.stringify({r9,name,v}));
   agg.nodes+=stats.n;agg.max=Math.max(agg.max,stats.max);agg.cap+=stats.cap;agg.closed+=stats.complete;
  }
  console.log('mask',name,'completion',mode,JSON.stringify(agg));
 }
}
function fano(){
 const lines=new Map();
 for(let a=1;a<=7;a++)for(let b=a+1;b<=7;b++){
  const x=[a,b,a^b].sort((a,b)=>a-b);lines.set(x.join(","),x);
 }
 const V=[...lines.values()].flatMap(L=>L.map(p=>[p,L]));
 return V.map(([p,L])=>V.map(([q,M])=>Number(!L.includes(q)&&!M.includes(p))));
}
const Gpos=fano();
lookahead=false;
for(const mode of [0,1]){
 high=[];fixed=0;special=0;goal=21;lowCount=0;want=[0];Psets=[];Csets=[];
 stats={n:0,max:0,cap:0,complete:0};
 const t=Gpos.slice(0,19).map(R=>R.slice(0,19).reduce((S,x,i)=>S|x<<i,0)),z=Array(19).fill(0);
 const ret=rec(t,t.map(x=>((1<<19)-1)^x),z.slice(),z.slice(),0,mode);
 assert(ret&&[false,true].some(flip=>ret.A.every((a,i)=>Gpos.every((_,j)=>(a>>j&1)===Gpos[flip&&i>=19?39-i:i][flip&&j>=19?39-j:j]))));
 console.log('Fano flag positive signed typed-completion passes mode',mode);
}
console.log('PASS six degree-nine scoped bridge projection r='+r9);
