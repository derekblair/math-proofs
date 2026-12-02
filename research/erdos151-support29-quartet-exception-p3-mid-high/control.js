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
const todo=[8,9];let tableau={};
for(const f of todo){
 if(!Number.isSafeInteger(f))continue;
 const types=[];
 let raw=0, counts=[0,0,0,0];
 const base=f===9?2:0;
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
 const catalogue=types.map(x=>x.L); tableau[f]=catalogue; console.log('F-link types at degree',f,catalogue.length);
}




const ord=tableau[8], exc=tableau[9].filter(A=>!A.some((a,i)=>pop(a)===4&&A.some((b,j)=>i<j&&pop(b)===4&&pop(a&b)>=4)));
assert.equal(exc.length,46);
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
assert.deepEqual(exc.filter(A=>slots(A,4).length===3).map(A=>edges(A,slots(A,4))).sort(),[0,0,1,1,1,1]);


const wide=x=>{let xs=[];for(;x;x&=x-1)xs.push(31-Math.clz32(x&-x));return xs;};
const choose=[
 exc.filter(A=>slots(A,4).length===3&&[0,2].includes(slots(A,2).length)&&edges(A,slots(A,4))===1),
 ord.filter(A=>slots(A,4).length===2),ord.filter(A=>!slots(A,4).length)
];
let high=[(1<<1)|(1<<4)|(1<<5),1|(1<<6)|(1<<7),(1<<3)|(1<<4)|(1<<5),(1<<2)|(1<<6)|(1<<7),5,5,10,10];
const At=Array(8).fill(0),Nt=Array(8).fill(0),Lt=Array(8).fill(0),Mt=Array(8).fill(0);
for(let i=0;i<8;i++)At[i]=high[i];
for(const [i,j] of [[4,5],[6,7]]){At[i]|=1<<j;At[j]|=1<<i;Lt[i]|=1<<j;Lt[j]|=1<<i;}
for(let i=0;i<8;i++)Nt[i]=255^At[i];
let stats={n:0,max:0,cap:0,complete:0},fixed=8,special=4,goal=29,lowCount=10;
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
const deg=i=>i<special?9:8;
let want=[],Csets=[],Psets=[];
const isH=(i,j)=>((high[i]||0)>>j)&1;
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
   const exact=isH(i,j)||isL||(M[i]>>j&1);
   if(k>ex||wide(common).some(v=>A[v]&common))return null;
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
 const open=wide(all&~C).sort((i,j)=>pop(A[j])-pop(A[i])||deg(j)-deg(i)||(mode===1?j-i:i-j));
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
   if(isH(i,v)||Wd[t]===2&&(M[i]>>v&1)||Wd[t]===3&&(L[i]>>v&1))return false;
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






const T=[[0,2],[0,3],[1,3],[2,3]], E=[2,5,2,0], Ctl={mark:0,exit:0,gen:0};
const seeds=[],seen=new Set();
function addSeed(G,iv,labs,hit,Eodd,V,targets,sp,haps,n0){
 const N=Array(n0).fill(0).map((_,i)=>1<<i),A=Array(n0).fill(0),H=A.slice(),L=A.slice(),M=A.slice();
 const q0=4+G.length, put=(T,i,j)=>{T[i]|=1<<j;T[j]|=1<<i;};
 function edge(i,j,T){put(A,i,j);if(T)put(T,i,j);}
 edge(0,1,M);edge(1,2,H);
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)if(!(E[i]>>j&1))put(N,i,j);
 for(let i=0;i<G.length;i++){
  for(const e of T[G[i]])edge(i+4,e,H);
  for(let j=0;j<i;j++)if(G[i]===G[j]){
   if(G[i]===iv)edge(i+4,j+4,L);else put(N,i+4,j+4);
  }
 }
 for(let i=0;i<2;i++){edge(q0+i,labs[i],H);put(N,q0+(i^1),labs[i]);}
 edge(q0,q0+1,H);
 for(let i=0;i<V.length;i++){
  edge(V[i],targets[i],L);for(const e of T[G[V[i]-4]])edge(e,targets[i],null);
 }
 function patch(q,x,omit){
  edge(q0+q,x,L);edge(q0+(q^1),x,null);edge(labs[q],x,null);
  if(omit)put(N,labs[q^1],x);
 }
 for(let i=0;i<2;i++)for(const x of wide(hit[i]))patch(i,x,false);
 for(const [i,x,a] of haps)patch(i,x,a);
 if((H[sp[0]]|L[sp[0]]|M[sp[0]])>>sp[1]&1)return;
 edge(sp[0],sp[1],L);if(A.some((x,i)=>x&N[i]))return;
 const Cs=H.map((x,i)=>(i<4?exc:ord).filter(W=>key(W)===pop(H[i])+','+pop(L[i])));
 if(Cs.some(c=>!c.length))return;
 const k=[...A,...N,...L,...H,...M].join(',');
 if(seen.has(k))return;seen.add(k);Ctl.gen++;
 seeds.push({A,N,L,H,M,Cs});
}
for(let j=0;j<81;j++)for(let r=0;r<4;r++){
 let n=[],z=j;for(let k=0;k<4;k++){n.push(z%3);z=Math.floor(z/3);}
 const G=n.flatMap((v,i)=>Array(v).fill(i)),q0=4+G.length;
 if(n[r]!==2||G.length>4)continue;
 const V=G.flatMap((g,i)=>Array(g===r?1:2).fill(i+4));
 for(let a=0;a<4;a++)for(let b=a+1;b<4;b++){
  const labs=[a,b],h=[0,1,1,0];
  G.forEach(k=>T[k].forEach(e=>h[e]++));labs.forEach(e=>h[e]++);
  if(h.some(x=>x>3))continue;
  const ca=E[a]&~(1<<b),cb=E[b]&~(1<<a);
  for(let q=0;q<16;q++)for(let w=0;w<16;w++){
   if(q&~ca||w&~cb)continue;
   const caps=[2-pop(q),2-pop(w)];
   Ctl.mark++;
   function recP(B,mm){
    if(B.length===V.length){
     Ctl.exit++;
     const rB=B.filter(i=>i===1).length;
     const LO=h.map((_,i)=>(q>>i&1)+(w>>i&1)+Number(i===1)*rB);
     const odd=h.map((x,i)=>(x+LO[i])%2===0?i:-1).filter(x=>x>=0);
     if(odd.length>1)return;
     const bgs=Array.from({length:mm+1},()=>[]);
     B.forEach((v,i)=>bgs[v].push(G[V[i]-4]));
     for(let u=0;u<=mm;u++)for(let v=u+1;v<=mm;v++){
      if(u<4&&v<4)continue;
      if(odd.length?(u!==odd[0]):u<4)continue;
      const s=[u,v], need=[];
      let ok=true;
      for(let i=4;i<mm;i++)if(!s.includes(i)&&bgs[i].length){
       if(bgs[i].length!==1||i===q0||i===q0+1){ok=false;break;}
       need.push(i);
      }
      if(!ok)continue;
      const el=LO.slice();if(u<4)el[u]++;
      if(rB===2&&(h[1]!==1||el[1]!==4))continue;
      function patches(k,hs){
       if(k===need.length){
        const c=caps[0]+caps[1];
        for(const x of s.filter(x=>x>=4)){
         if(c&&x>=q0&&x<q0+2)continue;
         if(c&&u<4&&(q|w)>>u&1)continue;
         if(s.some(y=>y>=4&&(bgs[y].length+Number(y===x)*c+1)%2!==0))continue;
         const extra=[];
         for(let i=0;i<2;i++)if(caps[i]){if(caps[i]>1){extra.length=0;break;}extra.push([i,x,c===1]);}
         if(extra.length!==c)continue;
         addSeed(G,r,labs,[q,w],odd,V,B,s,[...hs,...extra],Math.max(mm,v+1));
        }
        return;
       }
       const x=need[k],g=bgs[x][0],P=T[g];
       if(g===0)return;
       if(labs.some(l=>P.includes(l)))return;
       for(let i=0;i<2;i++)if(caps[i]&&(x>=q0+2?(P.filter(e=>E[labs[i]]>>e&1).length===1):T[G[x-4]].includes(labs[i])&&T[G[x-4]].some(e=>P.includes(e)))){
        caps[i]--;hs.push([i,x,true]);patches(k+1,hs);hs.pop();caps[i]++;
       }
      }
      patches(0,[]);
     }
     return;
    }
    const source=V[B.length],g=G[source-4];
    for(let v=g===0?1:4;v<=mm;v++){
     if(v>1&&v<4||v===source||v<q0&&v>=4&&G[v-4]===g)continue;
     if(v===1&&B.includes(1)&&h[1]!==1)continue;
     if(v===1&&B.filter(x=>x===1).length>=2)continue;
     if(B.some((x,i)=>x===v&&V[i]===source))continue;
     if(v>=4&&B.some((x,i)=>x===v&&G[V[i]-4]===g))continue;
     if(B.length&&V[B.length-1]===source&&v<B[B.length-1])continue;
     if(v<q0&&B.some((x,i)=>x===source&&V[i]===v))continue;
     B.push(v);recP(B,mm+Number(v===mm));B.pop();
    }
   }
   recP([],q0+2);
  }
 }
}
console.log('P3 mid/high d1 mates and spare signed seeds',JSON.stringify(Ctl));
for(const mode of [0,1]){
 let total=0,m=0,cap=0,co=0;
 for(const z of seeds){
  high=z.H;fixed=z.A.length;special=4;goal=29;lowCount=z.L.reduce((s,x)=>s+pop(x),0)/2;want=[lowCount];Csets=z.Cs.slice(0,4);Psets=z.Cs;
  for(const W of Csets.concat(Psets).flat()){ORD.set(W,W.map(pop));AUT.set(W,autos(W));}
  stats={n:0,max:0,cap:0,complete:0};
  const out=rec(z.A.slice(),z.N.slice(),z.L.slice(),z.M.slice(),0,mode);
  if(out)throw Error('candidate, inconclusive');
  total+=stats.n;m=Math.max(m,stats.max);cap+=stats.cap;co+=stats.complete;
 }
 console.log('P3 mid/high d1 Q2R0 signed mode',mode,JSON.stringify({total,m,cap,co}));
}

{

const T=[[0,2],[0,3],[1,3],[2,3]], adj=(i,j)=>i===1&&(j===0||j===2)||j===1&&(i===0||i===2);
const name=(x)=>T[x].join('');
function alloc(L,c,ok){
 if(c.reduce((x,y)=>x+y,0)!==L.length||c.some(v=>v<0))return false;
 function g(i){if(i===L.length)return true;for(let j=0;j<3;j++)if(c[j]&&ok(L[i],j)){c[j]--;const z=g(i+1);c[j]++;if(z)return true;}return false;}
 return g(0);
}
const out=[];
for(let j=0;j<81;j++)for(let d=0;d<4;d++){
 let n=[],v=j;for(let i=0;i<4;i++){n.push(v%3);v=(v-v%3)/3;}
 if(n[d]!==2)continue;
 for(let a=0;a<4;a++)for(let b=a;b<4;b++){
  const h=[0,1,1,0],labs=[a,b];
  T.forEach((g,i)=>g.forEach(e=>h[e]+=n[i]));labs.forEach(e=>h[e]++);
  if(h.some(v=>v>3))continue;
  for(let z=0;z<=Math.min(2,2*n[0]-(d===0?2:0));z++){
   if(z===2&&h[1]!==1)continue;
   const L=n.flatMap((m,i)=>Array(2*m-(i===d?2:0)-(i===0?z:0)).fill(i));
   for(let J=0;J<16;J++){
    if(J>>a&1||J>>b&1)continue;
    for(let R=0;R<16;R++){
     if(R&~J||pop(R)>2||(R&3)===3||(R&6)===6)continue;
     for(let U=0;U<16;U++) for(let V=0;V<16;V++){
      if(U&~J||V&~J||pop(U)>2||pop(V)>2)continue;
      const hits=[U,V,R],cap=hits.map(s=>2-pop(s));
      let ok=true,l=[0,z,0,0];
      for(let i=0;i<4;i++){
       const u=U>>i&1,v=V>>i&1,r=R>>i&1;
       if((u&&!adj(i,a))||(v&&!adj(i,b))||(r&&(u!==Number(adj(i,a))||v!==Number(adj(i,b))))||(!r&&u&&v)){ok=false;break;}
       l[i]+=u+v+r;
       if((l[i]+h[i])%2!==1||(i===1&&z===2&&l[i]!==4)){ok=false;break;}
       if(!exc.some(W=>slots(W,4).length===h[i]&&slots(W,2).length===l[i]&&edges(W,slots(W,2))>=r*(u+v)&&(T[d].includes(i)?edges(W,slots(W,4))>=1:true))){ok=false;break;}
      }
      if(!ok)continue;
      function can(g,t){
       const P=T[g];
       if(t===2)return P.every(e=>!labs.includes(e)&&!(J>>e&1));
       const q=labs[t];if(P.includes(q))return false;
       if(P.filter(e=>adj(e,q)).length===1&&P.some(e=>!adj(e,q)&&(J>>e&1))&&P.every(e=>!adj(e,q)||!(J>>e&1)))return true;
       return P.some(i=>{const j=P.find(e=>e!==i), k=T.findIndex(S=>S.includes(i)&&S.includes(q));return k>=0&&n[k]>0&&(J>>j&1);});
      }
      if(alloc(L,cap,can))out.push({n,d,labs,z,J,U,V,R,h,l});
     }
    }
   }
  }
 }
}
assert(alloc([0,1],[1,0,1],(i,j)=>i===0?j===0:j===2));
assert(!alloc([0,1],[1,0,1],(i,j)=>i===0&&j===0));
assert.deepEqual(out,[{"n":[1,2,0,1],"d":1,"labs":[1,1],"z":0,"J":8,"U":0,"V":0,"R":0,"h":[3,3,3,3],"l":[0,0,0,0]}]);
console.log('P3 mid/high d1 Q2R1 terminal',JSON.stringify(out[0]));

}

{

const T=[[0,2],[0,3],[1,3],[2,3]], adj=(i,j)=>i===1&&(j===0||j===2)||j===1&&(i===0||i===2);
const name=(x)=>T[x].join('');
function alloc(L,c,ok){
 if(c.reduce((x,y)=>x+y,0)!==L.length||c.some(v=>v<0))return false;
 function g(i){if(i===L.length)return true;for(let j=0;j<3;j++)if(c[j]&&ok(L[i],j)){c[j]--;const z=g(i+1);c[j]++;if(z)return true;}return false;}
 return g(0);
}

const pa=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)pa.push([i,j]);
const out=[];
for(let j=0;j<81;j++)for(let d=0;d<4;d++){
 let n=[],v=j;for(let i=0;i<4;i++){n.push(v%3);v=(v-v%3)/3;}
 if(n[d]!==2||n.reduce((x,y)=>x+y,0)>3)continue;
 if(n[0]&&d!==0)continue;
 for(let a=0;a<6;a++)for(let b=a;b<6;b++){
  const h=[0,1,1,0],labs=[...pa[a],...pa[b]];
  T.forEach((g,i)=>g.forEach(e=>h[e]+=n[i]));labs.forEach(e=>h[e]++);
  if(h.some(v=>v>3))continue;
  const z=d===0?2:0;
  if(z===2&&h[1]!==1)continue;
  const L=n.flatMap((m,i)=>Array(2*m-(i===d?2:0)-(i===0?z:0)).fill(i));
  const H=labs.map((l,i)=>15&~(1<<labs[i^1])&([2,5,2,0][l]));
  const sets=H.map(w=>Array.from({length:16},(_,i)=>i).filter(u=>!(u&~w)));
  for(const u of sets[0])for(const v of sets[1])for(const w of sets[2])for(const x of sets[3]){
   const e=[u,v,w,x], l=[0,z,0,0],cap=e.map(i=>2-pop(i));let ok=true;
   for(let i=0;i<4;i++){
    for(let k=0;k<4;k++)l[i]+=e[k]>>i&1;
    const qty=Number((u&v)>>i&1)+Number((w&x)>>i&1);
    if((l[i]+h[i])%2!==1||i===1&&z===2&&l[i]!==4||!exc.some(A=>slots(A,4).length===h[i]&&slots(A,2).length===l[i]&&edges(A,slots(A,2))>=qty&&(T[d].includes(i)?edges(A,slots(A,4))>=1:true))){ok=false;break;}
   }
   if(!ok)continue;
   function sink(){
    function fin(i){
     if(cap.every(x=>!x))return true;
     if(cap.every(c=>c>0)&&T.some((G,k)=>n[k]&&labs.every(l=>G.includes(l)))){
      cap.forEach((_,i)=>cap[i]--);let y=fin(0);cap.forEach((_,i)=>cap[i]++);if(y)return true;
     }
     const a=cap.findIndex(c=>c>0);
     for(let b=a+1;b<4;b++)if(cap[b]&&(a>>1)!==(b>>1)&&labs[a]!==labs[b]&&labs[a]!==labs[b^1]&&labs[b]!==labs[a^1]){
      cap[a]--;cap[b]--;let y=fin(0);cap[a]++;cap[b]++;if(y)return true;
     }
     return false;
    }
    return fin(0);
   }
   function can(g,t){
    const P=T[g],q=labs[t],m=labs[t^1];
    if(P.includes(q)||P.includes(m))return false;
    if(P.filter(i=>adj(i,q)).length===1)return true;
    return P.some(i=>{const k=T.findIndex(S=>S.includes(i)&&S.includes(q));return k>=0&&n[k]>0;});
   }
   function g(i){
    if(i===L.length)return sink();
    for(let t=0;t<4;t++)if(cap[t]&&can(L[i],t)){cap[t]--;const y=g(i+1);cap[t]++;if(y)return true;}
    return false;
   }
   if(g(0))out.push({n,d,labs,e,h,l,L,z});
  }
 }
}
assert.deepEqual(out,[{"n":[0,2,0,1],"d":1,"labs":[0,1,1,2],"e":[0,0,0,0],"h":[3,3,3,3],"l":[0,0,0,0],"L":[1,1,3,3],"z":0}]);
console.log('P3 mid/high d1 Q4R0 terminal',JSON.stringify(out[0]));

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

for(const mode of [0,1]){
 high=[];fixed=0;special=0;goal=21;lowCount=0;want=[0];Psets=[];Csets=[];
 stats={n:0,max:0,cap:0,complete:0};
 const t=Gpos.slice(0,19).map(R=>R.slice(0,19).reduce((S,x,i)=>S|x<<i,0)),z=Array(19).fill(0);
 const ret=rec(t,t.map(x=>((1<<19)-1)^x),z.slice(),z.slice(),0,mode);
 assert(ret&&[false,true].some(flip=>ret.A.every((a,i)=>Gpos.every((_,j)=>(a>>j&1)===Gpos[flip&&i>=19?39-i:i][flip&&j>=19?39-j:j]))));
 console.log('Fano flag positive signed typed-completion passes mode',mode);
}
console.log('PASS adjacent mid/high P3 exact subreceipts');

const twin=[];
for(const A of exc)for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)
 if(Math.min(pop(A[i]),pop(A[j]))===3&&Math.max(pop(A[i]),pop(A[j]))===4&&A.filter(x=>x===((1<<i)|(1<<j))).length>=2)
 twin.push([key(A),A,i,j]);
assert.deepEqual(twin,[["1,4",[48,416,192,192,385,3,268,30,82],6,7]]);
const I=ord.find(A=>key(A)==='0,4'&&edges(A,slots(A,2))===0),L0=slots(I,2);
for(const i of L0)for(const j of L0)if(i<j&&I[i]&I[j]){
 const [x,y]=wide(I[i]^I[j]);assert.equal(I[x]>>y&1,1);
}
const D0=exc.find(A=>key(A)==='3,0'&&edges(A,slots(A,4))===1),H0=slots(D0,4);
const H1=H0.filter(i=>D0[i]&subset(H0));
assert(slots(D0,3).every(i=>(D0[H1[0]]|D0[H1[1]])>>i&1));
console.log('P3 mid/high twin unique h1/l4, overlap witnesses and reciprocal dominance PASS');
