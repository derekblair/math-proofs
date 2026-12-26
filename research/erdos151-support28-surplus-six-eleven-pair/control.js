'use strict';
const {readFileSync}=require('node:fs'), assert=require('node:assert/strict');
const dir=process.argv[2];
const pop=x=>x.toString(2).replaceAll('0','').length;
const pos=x=>Array.from({length:12},(_,i)=>i).filter(i=>x>>i&1);
const A=(f,t)=>JSON.parse(readFileSync(dir+'/ATLAS-'+f+'.log')).types.filter(r=>r.maxThreshold==='inf'||r.maxThreshold>t).map(r=>r.adj);

const ord=A(8,6); assert.equal(ord.length,7);
const Pchart=ord.filter(w=>w.filter(x=>pop(x)===4).length===2&&w.filter(x=>pop(x)===2).length===2);
assert.equal(Pchart.length,1);
{
 const w=Pchart[0], H=w.map((x,i)=>pop(x)===4?i:-1).filter(i=>i>=0);
 const [a,b]=H.map((h,i)=>pos(w[h]&~w[H[1-i]]));
 assert.equal(a.length,2);assert.equal(b.length,2);
 assert(a.every(x=>b.every(y=>w[x]>>y&1)));
}

const ex=A(11,0).filter(W=>!W.some((u,i)=>pop(u)===4&&W.some((v,j)=>j>i&&pop(v)===4&&pop(u&v)>=2)));
const specialized=ex.filter(W=>W.filter(x=>pop(x)===4).length===3&&W.every(x=>pop(x)!==2));
assert.equal(specialized.length,7);
const highs=W=>W.map((x,i)=>pop(x)===4?i:-1).filter(i=>i>=0);
const bit=(W,i,j)=>W[i]>>j&1;
const candidates=[];
for(const W of specialized)for(const p of highs(W)) {
 const hh=highs(W).filter(x=>x!==p), [q,r]=hh;
 if(!bit(W,q,p)||!bit(W,r,p)||bit(W,q,r))continue;
 for(const [a,b] of [[q,r],[r,q]]) {
  for(const x of pos(W[a]))for(const y of pos(W[b])) {
   if([a,p,b].includes(x)||[a,p,b,x].includes(y)||bit(W,b,x)||bit(W,a,y)||bit(W,p,x)||bit(W,p,y))continue;
   const shared=[a,p,b,x,y], own=(v)=>pos(W[v]).filter(i=>!shared.includes(i));
   assert.deepEqual([a,p,b].map(v=>own(v).length),[2,2,2]);
   candidates.push({W,shared,own:[a,p,b].map(own),xy:bit(W,x,y)});
  }
 }
}
console.log("remaining complete-link markings",candidates.length);
const opts=[];
for(const l of candidates)for(const r of candidates)if(l.xy===r.xy) {
 const N=20, E=Array.from({length:N},()=>Array(N).fill(-1)), lm=[],rm=[];
 l.shared.forEach((v,i)=>lm[v]=i+2);r.shared.forEach((v,i)=>rm[v]=i+2);
 let n=7;
 for(let j=0;j<11;j++)if(lm[j]===undefined)lm[j]=n++;
 for(let j=0;j<11;j++)if(rm[j]===undefined)rm[j]=n++;
 assert.equal(n,19);
 const set=(u,v,d)=>{if(E[u][v]>=0&&E[u][v]!==d)return false;E[u][v]=E[v][u]=d;return true;};
 for(const u of [0,1]) {
  const W=u?r.W:l.W, map=u?rm:lm;
  for(let v=0;v<N;v++)if(u!==v)assert(set(u,v,Number(map.includes(v))));
  for(let i=0;i<11;i++)for(let j=0;j<i;j++)assert(set(map[i],map[j],bit(W,i,j)));
 }
 assert(set(5,19,1)&&set(6,19,1));
 let ok=true;
 for(let i=0;i<3;i++){
  // Each P link has the unique 2H/2L ordinary chart: its four
  // exclusive neighbors split into two independent sides complete across.
  const left=l.own[i].map(v=>lm[v]),right=r.own[i].map(v=>rm[v]), p=2+i;
  for(const x of left)for(const y of right)ok=set(x,y,1)&&ok;
  const ns=[0,1,...left,...right,...[3,2,3].slice(i,i+1),[5,4,6][i]];
  assert.equal(new Set(ns).size,8);
  for(let j=0;j<N;j++)if(j!==p)ok=set(p,j,Number(ns.includes(j)))&&ok;
 }
 if(ok)opts.push({E,CW:[l.W,r.W]});
}
console.log("compatible complete-interface seeds",opts.length);

const choose=[ord, specialized], high=Array(20).fill(0);
const wide=x=>{let xs=[];for(;x;x&=x-1)xs.push(31-Math.clz32(x&-x));return xs;};
let stats={n:0,max:0,cap:0,complete:0},fixed=8,special=4,goal=28,lowCount=10;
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
const deg=i=>i<special?11:8;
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
for(const p of [2,3,4])for(const e of [0,1]){high[p]|=1<<e;high[e]|=1<<p;}
special=2; goal=28; lowCount=120; want=Array.from({length:121},(_,i)=>i);
const L=Array(20).fill(0), M=L.slice();
for(const [i,j] of [[2,3],[3,4],[2,5],[4,6],[5,19],[6,19]]){L[i]|=1<<j;L[j]|=1<<i;}
for(const mode of [0,1]){
let total={n:0,max:0,cap:0,complete:0};
for(const {E,CW} of opts) {
 Csets=CW.map(w=>[w]);
 Psets=Array.from({length:28},(_,i)=>i>=2&&i<=4?Pchart:ord.filter(w=>w.every(x=>pop(x)!==4)));
 const A=E.map(r=>r.reduce((a,x,i)=>a|(Number(x===1)<<i),0)),N=E.map((r,j)=>r.reduce((a,x,i)=>a|(Number(x===0||i===j)<<i),0));
 stats={n:0,max:0,cap:0,complete:0};
 const out=rec(A,N,L.slice(),M.slice(),0,mode);
 if(out)throw Error('candidate '+JSON.stringify({out}));
 total.n+=stats.n;total.max=Math.max(total.max,stats.max);total.cap+=stats.cap;total.complete+=stats.complete;
}
assert.equal(total.cap,0);assert.equal(total.complete,0);
console.log("mode",mode,JSON.stringify(total));
}
