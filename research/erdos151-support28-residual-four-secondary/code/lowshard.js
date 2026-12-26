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
const fs=require('node:fs'),tableau={};
const DS=(process.env.DS||'9,9,10,10').split(',').map(Number), E=DS.length;
assert.deepEqual(DS,[9,9,10,10]);
for(const f of [8,...new Set(DS)]) {
 const R=JSON.parse(fs.readFileSync(process.argv[2]+'/ATLAS-'+f+'.log'));
 tableau[f]=R.types.filter(t=>t.maxThreshold==='inf'||t.maxThreshold>6-2*(f-8)).map(t=>t.adj);
}
const pos=x=>Array.from({length:12},(_,i)=>i).filter(i=>x>>i&1);
const ord=tableau[8], chartsByDeg={8:ord};
for(const f of new Set(DS)) chartsByDeg[f]=tableau[f].filter(A=>!A.some((a,i)=>pop(a)===4&&A.some((b,j)=>i<j&&pop(b)===4&&pop(a&b)>=13-f)));
for(const f of new Set(DS))console.log("atlas",f,tableau[f].length,chartsByDeg[f].length);
const exc=chartsByDeg[9]||[];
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
if(exc.length)assert.equal(Math.max(...exc.map(A=>slots(A,4).length)),3);
const hcaps=DS.map(f=>Math.max(...chartsByDeg[f].map(A=>slots(A,4).length))), hbudget=hcaps.reduce((a,b)=>a+b,0);
console.log("exception caps",hcaps);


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
const deg=i=>i<special?DS[i]:8;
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
   const p=pop(A[i]);if(p>deg(i)||p+pop(all&~(A[i]|N[i]|C))+goal-n<deg(i))return null;
   if(p===deg(i))for(const j of wide(all&~(A[i]|N[i]))){const z=edge(i,j,0);if(z<0)return null;changed+=z;}
  }
  for(let i=0;i<n;i++)for(const j of wide(A[i]&~((1<<(i+1))-1))){
   const common=A[i]&A[j], k=pop(common), isL=L[i]>>j&1, ex=isH(i,j)?4:isL?2:3;
   const exact=true;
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

  for(let r=special;r<n;r++)if(!high[r]&&pop(L[r])===2){
    const [a,b]=wide(L[r]);
    let z=edge(a,b,0);if(z<0)return null;changed+=z;
    for(const w of wide(A[r]&A[a])){z=edge(b,w,0);if(z<0)return null;changed+=z;}
    for(const w of wide(A[r]&A[b])){z=edge(a,w,0);if(z<0)return null;changed+=z;}
    for(const w of wide(A[a]&A[b])){z=edge(r,w,0);if(z<0)return null;changed+=z;}
  }
  for(let r=special;r<n;r++)if(!(high[r]||L[r]))for(const i of wide(A[r])){
   for(const j of wide(A[r]&N[i]&~((1<<(i+1))-1))){
    const T=A[r]&A[i]&A[j], c=pop(T);
    if(c>2)return null;
    const sealed=(C>>r&1)||(C>>i&1)||(C>>j&1)||pop(A[r])===deg(r)||pop(A[i])===deg(i)||pop(A[j])===deg(j);
    if(!sealed)continue;
    const P=all&~(N[r]|N[i]|N[j]);
    if(!P)return null;
    if(mode===0&&!c&&pop(P)===1){
      const [v]=wide(P);
      for(const w of [r,i,j]){const z=edge(w,v,1);if(z<0)return null;changed+=z;}
    }
   }
  }
 }
 const open=wide(all&~C).sort((i,j)=>(deg(i)-pop(A[i]))-(deg(j)-pop(A[j]))||pop(A[j])-pop(A[i])||deg(j)-deg(i)||i-j);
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
   if(Wd[t]===2&&!(L[i]>>v&1))return false;
   if(isH(i,v)||Wd[t]===2&&(M[i]>>v&1)||Wd[t]===3&&(L[i]>>v&1))return false;
   return true;
  }
  function adj(u,v,z){
   if(u>=n||v>=n){const w=u<n?u:v;return !z||w>=n||!(C>>w&1)&&pop(A[w])<deg(w);}
   if(!z)return !(A[u]>>v&1);
   const nn=A[u]&A[v], cap=isH(u,v)?4:L[u]>>v&1?2:3;
   if(pop(nn|1<<i)>cap||wide(nn|1<<i).some(w=>A[w]&(nn|1<<i)))return false;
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
   for(let s=vals.length-1;s>=0;s--){
    const v=vals[s];if(v<special)continue;
    if(vals.slice(0,s).some(w=>w>=special&&[A,N,L,M,high].every(Z=>!(((Z[v]||0)^(Z[w]||0))&~((1<<v)|(1<<w))))))vals.splice(s,1);
   }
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







const family=String(process.env.FAMILY||'7');
const threeE={empty:[],same:[[0,1]],different:[[0,2]],pathHighCenter:[[0,2],[1,2]],pathLowCenter:[[0,1],[0,2]],triangle:[[0,1],[0,2],[1,2]]};

const families={empty:[],single:[[0,1]],twoIndependent:[[0,1],[2,3]],star:[[0,1],[0,2],[0,3]],triangle:[[0,1],[1,2],[0,2]],p4:[[0,1],[1,2],[2,3]],c4:[[0,1],[1,2],[2,3],[0,3]],paw:[[0,1],[1,2],[0,2],[0,3]],diamond:[[0,1],[0,2],[0,3],[1,2],[1,3]],p3:[[0,1],[1,2]]};

const eEdges=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]].filter((_,i)=>Number(family)>>i&1);assert(eEdges.length<6);
const maskE=Array(E).fill(0);for(const e of eEdges)cv(maskE,e);
const ePerm=autos(maskE).filter(p=>p.every((j,i)=>DS[j]===DS[i])).map(p=>eEdges.map(([i,j])=>eEdges.findIndex(([u,v])=>p[i]===u&&p[j]===v||p[i]===v&&p[j]===u)));
const T=[];for(let i=0;i<E;i++)for(let j=i+1;j<E;j++)if(!(maskE[i]>>j&1))T.push([i,j]);
const report={},allSeeds=[];let packetMode=0,eStatus=[];
function popEdge(W){return W.reduce((i,j)=>i+pop(j),0)/2;}
function cv(P,F,a){P[F[0]]|=1<<F[1];P[F[1]]|=1<<F[0];}
function subgroup(m){let a=[];for(let s=m;;s=(s-1)&m){a.push(s);if(!s)return a;}}
const allAtlas=new Map();for(const [key0,arr] of Object.entries(chartsByDeg))for(const W of arr){const s=key0+'|'+key(W);(allAtlas.get(s)||allAtlas.set(s,[]).get(s)).push(W);}
const bigGroup=T.findIndex(([i,j])=>DS[i]===10&&DS[j]===10);
const bridgePalettes=new Map();
function bridges(n,isBig){
 const key=n+','+isBig;if(bridgePalettes.has(key))return bridgePalettes.get(key);
 const jobs=[],ed=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)ed.push([i,j]);
 for(let s=0;s<2**ed.length;s++){
  if(!isBig&&((s&s-1)!==0||s>1))continue;
  const A=Array(n).fill(0);ed.forEach((e,i)=>{if(s>>i&1)cv(A,e)});
  if(A.some((r,i)=>pop(r)>2||wide(r).some(j=>A[j]&r)))continue;
  if(jobs.some(B=>equivalent(A,B,colors(A),colors(B))))continue;
  jobs.push(A);
 }
 bridgePalettes.set(key,jobs);return jobs;
}
const groupMemo=new Map(),little=new Map();
for(const [degree,base] of Object.entries(chartsByDeg))if(Number(degree)!==8){
 const charts=new Map();
 for(const W of base){
  const H=slots(W,4),q=H.length;
  const B=H.map(i=>H.reduce((m,j,k)=>m|((W[i]>>j&1)<<k),0));
  const a=charts.get(q)||[];
  if(!a.some(x=>equivalent(x,B,colors(x),colors(B))))a.push(B);
  charts.set(q,a);
 }
 little.set(Number(degree),charts);
}
function groupFits(f,D,k){
 const key=[f,k,...D.filter(x=>x.length).map(x=>x.join('.')).sort()].join('/');
 if(groupMemo.has(key))return groupMemo.get(key);
 const d=D.flatMap((A,j)=>A.map((m,i)=>[j,i,m]));
 let yes=false;
 for(const [n,charts] of little.get(f))if(n>=k)for(const H of charts){
  const X=[];
  function inj(i,u){
   if(i===d.length)return true;
   const [c,j,m]=d[i];
   for(let a=0;a<n;a++)if(!(u>>a&1)&&X.every((b,r)=>d[r][0]!==c||(H[a]>>b&1)===(m>>d[r][1]&1))){
    X.push(a);
    if(inj(i+1,u|1<<a))return true;
    X.pop();
   }
   return false;
  }
  if(inj(0,0)){yes=true;break;}
 }
 groupMemo.set(key,yes);return yes;
}
function cyclePartitions(n,min=4){
 if(!n)return [[]];
 const out=[];for(let a=min;a<=n;a++)for(const c of cyclePartitions(n-a,a))out.push([a,...c]);
 return out;
}
function gen(n,d,q,r,ls){
 const P=n.flatMap((v,i)=>Array(v).fill(i)),f=E+P.length+q+r.reduce((u,v)=>u+v,0)+r.cycle.reduce((u,v)=>u+v,0),b=E+P.length;
 assert(f<29); const H=Array(f).fill(0),N=H.map((_,i)=>1<<i),L=H.slice(), M=H.slice();
 eEdges.forEach((w,i)=>cv([L,M,H][eStatus[i]-2],w));
 for(let i=0;i<E;i++)for(let j=i+1;j<E;j++)if(!(maskE[i]>>j&1))cv(N,[i,j]);
 for(let i=0;i<P.length;i++){
  for(const j of T[P[i]])cv(H,[i+E,j]);
  for(let j=0;j<i;j++)if(P[i]===P[j])cv(d[P[i]][i-P.indexOf(P[i])]>>(j-P.indexOf(P[i]))&1?L:N,[i+E,j+E]);
 }
 let at=b;const path=r.map(k=>Array.from({length:k+2},()=>at++));
 for(const c of r.cycle){assert(c>=4);for(let i=0;i<c;i++)cv(H,[at+i,at+((i+1)%c)]);at+=c;}assert.equal(at,f);
 let y=0;
 for(const W of path){
  for(let i=1;i<W.length;i++)cv(H,[W[i-1],W[i]]);
  cv(H,[W[0],ls[y++]]);cv(H,[W[W.length-1],ls[y++]]);
 }
 if(H.slice(0,E).some((x,i)=>pop(x)>hcaps[i]))return;
 for(let i=E;i<f;i++)cv(N,wide(H[i]));
 const A=H.map((x,i)=>x|L[i]|M[i]);
 function highPin(i){
  const U=wide(H[i]);
  for(const W of little.get(DS[i]).get(U.length)||[]){
   const P=[];
   function inj(k,t){
    if(k===U.length)return true;
    const a=U[k];
    for(let b=0;b<W.length;b++)if(!(t>>b&1)&&P.every((c,j)=>
      (!(A[a]>>U[j]&1)||(W[b]>>c&1))&&(!(N[a]>>U[j]&1)||!(W[b]>>c&1)))){
      P.push(b);if(inj(k+1,t|1<<b))return true;P.pop();
    }
    return false;
   }
   if(inj(0,0))return true;
  }
  return false;
 }
 if(![2,3,0,1].every(highPin))return;
 
 for(let i=0;i<E;i++)if(DS[i]===9&&pop(H[i])===3){
  const t=wide(H[i]),e=edges(A,t);
  if(e>1)return;
  if(e===1)for(const j of t)for(const k of t)if(j<k&&!(A[j]>>k&1))cv(N,[j,k]);
 }
 if(N.some((x,i)=>x&A[i]))return;
 const C=Array.from({length:f-E},(_,i)=>2-pop(L[i+E])), ht=popEdge(H);
 const bundle=B=>B>>E, permitted=(a,i)=>{
  if(i<0)return true;
  if((A[E+a]|N[E+a]|H[E+a])>>i&1)return false;
  const p=H[E+a];
  if((p>>i&1)||(p&N[i]))return false;
  return true;
 };
 const avail=i=>C.reduce((b,_,k)=>b|(permitted(k,i)?1<<k:0),0);
 function packet(i,w,s){
  const special=i>=0&&i<E, h=i<0?0:pop(H[i]), low=(i>=E?2:special?pop(L[i]):0)+pop(w)+s;
  const charts=allAtlas.get((special?DS[i]:8)+'|'+h+','+low)||[];
  if(!charts.length)return false;
  const K=i<0?0:A[i], lo=i<0?0:L[i], hi=i<0?0:H[i];
  let W=K,need=new Map(),neg=new Map();
  if(i>=E)for(const j of wide(lo))need.set(j,H[j]);
  for(const j of wide(w).map(k=>k+E)){need.set(j,H[j]);W|=1<<j|H[j];}
  if(i>=0&&(W&N[i]))return false;
  if(pop(W)>(special?DS[i]:8))return false;
  const X=wide(W);
  const has=[];
  for(const a of X){
   const vals=new Map();
   for(const b of X)if(a!==b){
    let v=(A[a]>>b&1)?1:(N[a]>>b&1)?0:-1;
    for(const [u,k] of [[a,b],[b,a]])if(need.has(u)){
     const p=need.get(u)>>k&1;if(v>=0&&p!==v)return false;v=p;
    }
    vals.set(b,v);
   }
   has.push(vals);
  }
  for(const G of charts){
   const gd=G.map(pop), Y=X.map((j,k)=>[j,k]).sort((a,b)=>
    packetMode===1?b[0]-a[0]:Number(!!(hi>>b[0]&1))-Number(!!(hi>>a[0]&1))||Number(need.has(b[0]))-Number(need.has(a[0])));
   const maps=[];const full=(1<<G.length)-1;
   const forbHi=()=>{if(i<E)return 0;const Z=wide(hi).map(j=>maps[Y.findIndex(z=>z[0]===j)]);return G[Z[0]]&G[Z[1]];};
   function inject(t,u){
    if(t===Y.length){
     if(packetMode===1&&i>=E){const mask=forbHi();for(const j of wide(w))if(mask>>maps[Y.findIndex(z=>z[0]===j+E)]&1)return false;}
     return true;
    }
    const[j,k]=Y[t];
    for(const z of wide(full^u))if(((hi>>j&1)?gd[z]===4:gd[z]<4)&&(!(lo>>j&1)&&!need.has(j)||gd[z]===2)&&(i<0||!(M[i]>>j&1)||gd[z]===3)&&
       (packetMode===1||i<E||j<E||!(w>>(j-E)&1)||!need.has(j)||!(forbHi()>>z&1))&&
       maps.every((r,x)=>has[k].get(Y[x][0])<0||(G[z]>>r&1)===has[k].get(Y[x][0]))){
     maps.push(z);if(inject(t+1,u|1<<z))return true;maps.pop();
    }
    return false;
   }
   if(inject(0,0))return true;
  }
  return false;
 }
 const table=Array.from({length:f},()=>[]), spareSets=[];
 const B=C.reduce((x,y)=>x+y,0)+popEdge(L);
 const possible=[];for(let s=ht-B;s>=0;s-=3)possible.push(s);
 for(const s of possible){
  for(let i=0;i<f;i++){table[i]=[];for(const m of subgroup(avail(i)))for(let t=0;t<=s;t++)if(packet(i,m,t))table[i].push([m,t]);}
  if(table.some(x=>!x.length))continue;
  const F=[];for(const m of subgroup(avail(-1)))if(m)for(let t=0;t<=s;t++)if(packet(-1,m,t))F.push([m,t]);
  const ord=Array.from({length:f},(_,i)=>i).sort((a,b)=>table[a].length-table[b].length);
  const picks=Array(f).fill(null), mask=k=>C.reduce((m,x,i)=>m|(x?1<<i:0),0);
  let visits=0,S=0;
  function fixes(k,left){
   if(left<0)return;
   if(k===f){fresh([],left,-1);return;}
   const v=ord[k],m=mask();
   for(const [w,t] of table[v])if(!(w&~m)&&t<=left){
    for(const j of wide(w))C[j]--;picks[v]=[w,t];fixes(k+1,left-t);for(const j of wide(w))C[j]++;
   }
  }
  function fresh(P,left,prev){
   visits++;
   const m=mask();
   if(!m){
    if(left%2||left>2*s||left>0&&s<2)return;
    for(let four=0;four<=Math.floor(left/4);four++)addPure(P.concat(Array(four).fill([0,4]),Array(left/2-2*four).fill([0,2])));
    return;
   }
   function addPure(edges){
    const R=picks.concat(edges),ff=R.length;if(ff>goal)return;const ha=H.concat(Array(ff-f).fill(0)),la=L.concat(Array(ff-f).fill(0)),ma=M.concat(Array(ff-f).fill(0)),na=N.concat(Array.from({length:ff-f},(_,i)=>1<<(i+f)));
    const aa=A.concat(Array(ff-f).fill(0)), targets=C.map((_,i)=>wide(L[i+E]||0)), signs=[...na];
    for(let i=0;i<ff;i++)for(const j of wide(R[i][0])){
     const u=j+E;if(aa[u]>>i&1){
      if((ha[u]|la[u]|ma[u])>>i&1)return;
     }
     cv(aa,[u,i]);cv(la,[u,i]);targets[j].push(i);
     for(const v of wide(H[u]))cv(aa,[i,v]);
    }
    for(const W of targets){if(W.length!==2)return;cv(signs,W);}

    for(let j=0;j<n.length;j++){
     const o=n.slice(0,j).reduce((s,k)=>s+k,0), G=d[j];
     const done=new Set();
     for(let v=0;v<G.length;v++)if(G[v]&&!done.has(v)){
      const U=[v];done.add(v);
      for(let t=0;t<U.length;t++)for(const w of wide(G[U[t]]))if(!done.has(w)){done.add(w);U.push(w);}
      const ep=U.filter(i=>pop(G[i])===1);assert.equal(ep.length,2);
      const X=ep.map(i=>targets[o+i].filter(k=>!U.includes(k-E-o)));
      assert(X.every(x=>x.length===1));
      const [a,b]=X.map(x=>x[0]);
      if(U.length===3){throw Error('P group with a reciprocal P3');}
      else {assert.equal(U.length,2);if(a===b)return;cv(signs,[a,b]);}
     }
    }
    if(signs.some((x,i)=>x&aa[i]))return;
    const rr=R.map(O=>O[1]),type=rr.map((v,i)=>allAtlas.get((i<E?DS[i]:8)+'|'+pop(ha[i])+','+(pop(la[i])+v)));
    if(type.some(t=>!t?.length))return;
    function exactPin(i,fullLow=false) {
      const K=wide(aa[i]).sort((a,b)=>Number(ha[i]>>b&1)-Number(ha[i]>>a&1)||
       pop((aa[b]|signs[b])&aa[i])-pop((aa[a]|signs[a])&aa[i]));
      if(K.length>(i<E?DS[i]:8))return false;
      for(const W of type[i]){
       const Z=W.map(pop), U=K.map(j=>subset(Z.flatMap((z,k)=>
         (ha[i]>>j&1?z===4:z<4)&&(!(la[i]>>j&1)||z===2)&&(!(ma[i]>>j&1)||z===3)&&(!fullLow||z!==2||la[i]>>j&1)?[k]:[])));
       const X=[];
       function inj(k,v) {
        if(k===K.length)return true;
        const j=K[k];
        for(const z of wide(U[k]&~v)){
         if(X.some((h,g)=>((aa[j]>>K[g]&1)&&!(W[z]>>h&1))||((signs[j]>>K[g]&1)&&(W[z]>>h&1))))continue;
         X.push(z);if(inj(k+1,v|1<<z))return true;X.pop();
        }
        return false;
       }
       if(inj(0,0))return true;
      }
      return false;
    }
    if(![2,3,0,1].every(i=>exactPin(i)))return;
    function graph(k){
     const x=rr.findIndex(t=>t>0);
     if(x<0){
      if(![2,3,0,1].every(i=>exactPin(i,true)))return;
      for(let i=E;i<ff;i++)if((ha[i]||pop(aa[i])>=4)&&!exactPin(i,true))return;
      S++;
      add({A:aa.slice(),N:signs.slice(),H:ha,L:la.slice(),M:ma,type,s,meta:[n,d,q,r,ls]});return;
     }
     for(let j=Math.max(k,x+1);j<ff;j++)if(rr[j]&&!(signs[x]>>j&1)&&!((ha[x]|la[x]|ma[x])>>j&1)){
      const old=aa[x]>>j&1;rr[x]--;rr[j]--;cv(aa,[x,j]);cv(la,[x,j]);
      graph(rr[x]?j+1:0);
      rr[x]++;rr[j]++;la[x]^=1<<j;la[j]^=1<<x;
      if(!old){aa[x]^=1<<j;aa[j]^=1<<x;}
     }
    }
    graph(0);return;
   }
   const p=m&-m;
   for(let i=Math.max(0,prev);i<F.length;i++){
    const[w,t]=F[i];if(!(w&p)||w&~m||t>left)continue;
    for(const j of wide(w))C[j]--;P.push([w,t]);fresh(P,left-t,mask()&p?i:-1);P.pop();for(const j of wide(w))C[j]++;
   }
  }
  fixes(0,2*s);
  if(S){const k='d'+d.reduce((a,b)=>a+popEdge(b),0)+'/'+q+'/'+r+'c'+r.cycle+'/'+s;report[k]=(report[k]||0)+S;}
 }
}
const seen=new Set();
function add(x){
 const key0=[...x.A,...x.N,...x.H,...x.L,...x.M].join(',');
 if(!seen.has(key0)){seen.add(key0);allSeeds.push(x);}
}
function isoReps(seeds){
 const buckets=new Map(),out=[];
 for(const z of seeds){
  const n=z.A.length;
  const W=[z.A,z.N,z.H,z.L,z.M],base=Array.from({length:n},(_,v)=>v<E?DS[v]:0);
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
     const V=[q.A,q.N,q.H,q.L,q.M], order=[...Array(n).keys()].sort((a,b)=>Number(b<E)-Number(a<E)||pop(z.A[b])-pop(z.A[a]));
     const P=[];
     function go(i,used){
      if(i===n)return true;
      const a=order[i];
      for(let b=0;b<n;b++){
       if((used>>b&1)||next[a]!==cc[b]||((a<E)!==(b<E))||(a<E&&DS[a]!==DS[b]))continue;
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
function scan(){let count=0;
 const x=eStatus.filter(v=>v===4).length,k=eStatus.filter(v=>v===2).length;
  const space=4**T.length*(bigGroup<0?1:0.75);
  for(let z0=0;z0<space;z0++){
  let z=z0,n=[];for(let i=0;i<T.length;i++){const f=i===bigGroup?3:4;n.push(z%f);z=Math.floor(z/f);}

  const P=n.reduce((i,j)=>i+j,0);
  if(2*P+2*x>hbudget)continue;
  const baseH=DS.map((_,j)=>n.reduce((r,a,i)=>r+(T[i].includes(j)?a:0),0)+eEdges.reduce((r,e,i)=>r+(e.includes(j)&&eStatus[i]===4?1:0),0));
  if(baseH.some((h,j)=>h>hcaps[j]))continue;
  function over(ds,bd,D){
   if(ds.length<n.length){
    const i=ds.length;
    for(const A of bridges(n[i],i===bigGroup)){
     const e=popEdge(A), b=bd.map((v,j)=>v+(T[i].includes(j)?e:0));
     if(b.some((v,j)=>v>(DS[j]===9?1:5)))continue;
     over([...ds,A],b,D+e);
    }
    return;
   }
   const d=ds;
   
   if(D>3)return;
   if(DS.some((f,j)=>!groupFits(f,d.filter((_,i)=>T[i].includes(j)),baseH[j])))return;

   assert(D<=6);
   const flex=x+D-k;if(flex<0)return;
   for(let q=0;2*P+q+2*x<=hbudget&&q/2<=flex;q+=2){
    function paths(limited,A){
     if(A.length<q/2){for(let t=0;t<=limited;t++)paths(limited-t,A.concat(t));return;}
     for(let w=0;w<E**q;w++){
      let v=w,l=[];for(let j=0;j<q;j++){l.push(v%E);v=Math.floor(v/E);}
      if(baseH.some((h,j)=>h+l.filter(i=>i===j).length>hcaps[j]))continue;
      if(A.some((r,i)=>l[2*i]>l[2*i+1]||i>0&&(r<A[i-1]||r===A[i-1]&&E*l[2*i]+l[2*i+1]<E*l[2*i-2]+l[2*i-1])))continue;
      for(let c=0;c<=limited;c++)for(const cyc of cyclePartitions(c)){
       A.cycle=cyc;
       count++;gen(n,d,q,A,l);
      }
     }
    }
    paths(flex-q/2,[]);
   }
  }
  over([],Array(E).fill(0),0);
 }
 return count;
}
const modes=require('node:process').env.MODES==='ONE'?[0]:[0,1];
for(let u=0;u<3**eEdges.length;u++){
 let U=u;const S=Array.from({length:eEdges.length},()=>{const z=U%3;U=Math.floor(U/3);return z+2;});
 
 if(ePerm.some(p=>p.map(j=>S[j]).join('')<S.join('')))continue;
 if(require('node:process').env.STATUS&&require('node:process').env.STATUS!==S.join(''))continue;
 eStatus=S;
 let expected;
 for(const p of modes){
  packetMode=p;seen.clear();allSeeds.length=0;for(const k of Object.keys(report))delete report[k];
  const raw=scan(), equal=[...seen].sort();
  if(p===0)expected=equal;else assert.deepEqual(equal,expected);
  const digest=require('node:crypto').createHash('sha256').update(equal.join('\n')).digest('hex');
  console.log(family,'statuses',S.join(''),'packet mode',p,'raw',raw,JSON.stringify(report),'unique',allSeeds.length,'sha256',digest);
 }

 const reps=isoReps(allSeeds);
 console.log(family,'statuses',S.join(''),'fixed-exception signed-isomorphism reps',reps.length);
 for(const mode of (process.env.CMODE===undefined?modes:[+process.env.CMODE])){
  const sum={nodes:0,max:0,cap:0,whole:0};
  if(!require('node:process').env.NOCOMPLETE)for(const [r0,z] of reps.entries()){
   if(process.env.REP!==undefined&&r0!==Number(process.env.REP))continue;
   if(process.env.SHARDS&&r0%Number(process.env.SHARDS)!==Number(process.env.SHARD))continue;
   high=z.H;fixed=z.A.length;special=E;goal=28;lowCount=popEdge(z.L);want=[lowCount];Csets=z.type.slice(0,E);Psets=z.type;
   for(const W of Csets.concat(Psets).flat()){if(!ORD.has(W))ORD.set(W,W.map(pop));if(!AUT.has(W))AUT.set(W,autos(W));}
   stats={n:0,max:0,cap:0,complete:0};
   let out=null;
   if(family==='31'&&S.join('')==='34444'){
    assert.equal(z.M[0]>>1&1,1);
    const common=wide(z.A[0]&z.A[1]&~15);
    if(common.length>1)continue;
    for(let w=E;w<=z.A.length;w++){
     if(common.length&&w!==common[0])continue;
     if(w<z.A.length&&(((z.N[0]|z.N[1])>>w&1)||((z.A[2]|z.A[3])>>w&1)))continue;
     if(w===z.A.length&&w===goal){stats.cap++;continue;}
     const a=z.A.slice(),b=z.N.slice(),l=z.L.slice(),m=z.M.slice();
     if(w===a.length){a.push(0);b.push(1<<w);l.push(0);m.push(0);}
     cv(a,[0,w]);cv(a,[1,w]);cv(b,[2,w]);cv(b,[3,w]);
     out=rec(a,b,l,m,0,mode);if(out)break;
    }
   }else out=rec(z.A.slice(),z.N.slice(),z.L.slice(),z.M.slice(),0,mode);
   if(out)throw Error('candidate, inconclusive '+JSON.stringify({z,out}));
   if(process.env.REP!==undefined||process.env.SHARDS) console.log('isolated rep complete',r0,JSON.stringify(stats));
   sum.nodes+=stats.n;sum.max=Math.max(sum.max,stats.max);sum.cap+=stats.cap;sum.whole+=stats.complete;
  }
  console.log(family,'statuses',S.join(''),'completion mode',mode,JSON.stringify(sum));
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

for(const mode of [0,1]){
 high=[];fixed=0;special=0;goal=21;lowCount=0;want=[0];Psets=[];Csets=[];
 stats={n:0,max:0,cap:0,complete:0};
 const t=Gpos.slice(0,19).map(R=>R.slice(0,19).reduce((S,x,i)=>S|x<<i,0)),z=Array(19).fill(0);
 const ret=rec(t,t.map(x=>((1<<19)-1)^x),z.slice(),z.slice(),0,mode);
 assert(ret&&[false,true].some(flip=>ret.A.every((a,i)=>Gpos.every((_,j)=>(a>>j&1)===Gpos[flip&&i>=19?39-i:i][flip&&j>=19?39-j:j]))));
 console.log('Fano flag positive signed typed-completion passes mode',mode);
}
console.log('PASS scoped packet and typed completion replay',family);
