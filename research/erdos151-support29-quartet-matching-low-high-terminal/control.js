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
const make=()=>{
const W8=[56,112,224,193,131,7,14,28], W9=[112,336,224,384,131,261,7,28,42];
const pop=x=>{let k=0;for(;x;x&=x-1)k++;return k;};
const first=x=>31-Math.clz32(x&-x);
const inds=x=>{const a=[];for(;x;x&=x-1)a.push(first(x));return a;};
const autoOf=W=>{const auto=[];
 function go(P,U){if(P.length===W.length){auto.push([...P]);return;}
  const i=P.length;for(let j=0;j<W.length;j++)if(!(U>>j&1)&&P.every((k,h)=>(W[i]>>h&1)===(W[j]>>k&1)))go([...P,j],U|1<<j);
 }
 go([],0);return auto;
};
const at8=autoOf(W8),at9=autoOf(W9);
const stats={nodes:0,complete:0,cap:0,maxn:0};
function search(M, fixed, goal, mode, regular=false){
 const propagate=true;
 const A=M.map(r=>r.reduce((s,x,i)=>s|((x===1?1:0)<<i),0));
 const N=M.map(r=>r.reduce((s,x,i)=>s|((x===0?1:0)<<i),0));
 function rec(A,N,C){
  stats.nodes++; const n=A.length,all=(1<<n)-1;
  stats.maxn=Math.max(stats.maxn,n);
  const cap=i=>!regular&&i<4?9:8;
  function put(i,j,z){
   const p=1<<i,q=1<<j;
   if(z){
    if((N[i]&q)||(!(A[i]&q)&&((C&p)||(C&q)||pop(A[i])>=cap(i)||pop(A[j])>=cap(j))))return -1;
    if(A[i]&q)return 0;A[i]|=q;A[j]|=p;
   }else{
    if(A[i]&q)return -1;
    if(N[i]&q)return 0;N[i]|=q;N[j]|=p;
   }
   return 1;
  }
  while(true){
   let ch=0;
   for(let i=0;i<n;i++){
    const d=pop(A[i]);if(d>cap(i))return null;
    if(propagate&&d===cap(i)){
     const add=all&~(N[i]|A[i]);for(const j of inds(add)){N[i]|=1<<j;N[j]|=1<<i;ch++;}
    }
   }
   for(let i=0;i<n;i++)for(const j of inds(A[i]&~((1<<(i+1))-1))){
    let V=A[i]&A[j],m=pop(V),def=regular?3:i===0&&j===1?4:i===2&&j===3?2:3;
    if(m>def||inds(V).some(k=>A[k]&V))return null;
    const cmax=all&~(N[i]|N[j]);
    if(propagate&&(C>>i&1||C>>j&1||pop(A[i])===cap(i)||pop(A[j])===cap(j))&&pop(cmax)<def)return null;
    if(propagate&&m===def){
     for(const k of inds(A[i]&cmax&~A[j])){let x=put(j,k,0);if(x<0)return null;ch+=x;}
     for(const k of inds(A[j]&cmax&~A[i])){let x=put(i,k,0);if(x<0)return null;ch+=x;}
    }else if(mode===0&&propagate&&(C>>i&1||C>>j&1||pop(A[i])===cap(i)||pop(A[j])===cap(j))&&pop(cmax)===def){
     for(const k of inds(cmax)){let x=put(i,k,1);if(x<0)return null;ch+=x;x=put(j,k,1);if(x<0)return null;ch+=x;}
    }
   }
   if(!ch)break;
  }
  const todo=inds(all&~C).sort((a,b)=>pop(A[b])-pop(A[a])||(mode===1?b-a:a-b));
  if(!todo.length){
   stats.complete++;
   if(n!==goal||A.some((row,i)=>pop(row)!==cap(i)||inds(row).some(j=>pop(row&A[j])!==(regular?3:(i===0&&j===1||i===1&&j===0)?4:(i===2&&j===3||i===3&&j===2)?2:3))))return null;
   return {A,N};
  }
  const v=todo[0],K=inds(A[v]).sort((i,j)=>pop((A[j]|N[j])&A[v])-pop((A[i]|N[i])&A[v])),Uset=inds(all&~(A[v]|N[v]|C));
  const special=!regular&&(v===2||v===3), W=special?W9:W8, auto=special?at9:at8;
  const chart=Array(W.length).fill(-1),assign=[],mask=(1<<W.length)-1;
  function compatible(x,y,z){
   if(x>=n||y>=n){
    if(!z)return true;
    const u=x<n?x:y;
    return u>=n||(!(C>>u&1)&&pop(A[u])<cap(u));
   }
   if(z){if(N[x]>>y&1)return false;if(!(A[x]>>y&1)&&((C>>x&1)||(C>>y&1)||pop(A[x])>=cap(x)||pop(A[y])>=cap(y)))return false;}
   else if(A[x]>>y&1)return false;
   return true;
  }
  function fill(todo,at,newc,used){
   if(at===todo.length){
    const na=[...A,...Array(newc).fill(0)], nn=[...N,...Array(newc).fill(0)];
    const nall=(1<<(n+newc))-1,extra=nall^all;
    for(const k of inds(C))nn[k]|=extra;
    for(let k=n;k<n+newc;k++)nn[k]=C|1<<k;
    function edge(i,j,z){if(z){if(nn[i]>>j&1)return false;na[i]|=1<<j;na[j]|=1<<i;return pop(na[i])<=cap(i)&&pop(na[j])<=cap(j);}else{
     if(na[i]>>j&1)return false;nn[i]|=1<<j;nn[j]|=1<<i;return true;
    }}
    for(let i=0;i<W.length;i++){if(!edge(v,chart[i],1))return null;for(let j=i+1;j<W.length;j++)if(!edge(chart[i],chart[j],W[i]>>j&1))return null;}
    for(const j of inds(nall&~na[v]))if(!edge(v,j,0))return null;
    return rec(na,nn,C|1<<v);
   }
   const s=todo[at], vals=Uset.filter(u=>!(used>>u&1));
   if(n+newc<goal)vals.push(n+newc);else stats.cap++;
   for(const u of vals)if(chart.every((x,i)=>x<0||compatible(u,x,W[s]>>i&1))){
    chart[s]=u;const hit=fill(todo,at+1,newc+Number(u>=n),used|1<<u);
    chart[s]=-1;if(hit)return hit;
   }
   return null;
  }
  function place(k,used){
   if(k===K.length){
    if(auto.some(g=>{for(const x of assign){if(g[x]!==x)return g[x]<x;}return false;}))return null;
    const todos=inds(mask^used).sort((i,j)=>pop(W[j]&used)-pop(W[i]&used));
    return fill(todos,0,0,0);
   }
   for(const s of inds(mask^used))if(chart.every((u,t)=>u<0||compatible(K[k],u,W[s]>>t&1))){
    assign[k]=s;chart[s]=K[k];
    const r=place(k+1,used|1<<s);chart[s]=-1;assign.length=k;if(r)return r;
   }
   return null;
  }
  return place(0,0);
 }
 return rec(A,N,(1<<fixed)-1);
}
return {search,stats};
};

const P=n=>Array.from({length:n},(_,i)=>i);
function perms(L){return L.length?L.flatMap((v,i)=>perms(L.filter((_,j)=>i!==j)).map(a=>[v,...a])):[[]];}
const W=ord.find(A=>key(A)==='0,0');
function fit(M,x,chart){
 let F=P(M.length).filter(i=>M[x][i]===1).sort((i,j)=>M[j].filter(v=>v>=0).length-M[i].filter(v=>v>=0).length),I=Array(F.length).fill(-1);
 function rec(k,u){
  if(k===F.length)return true;
  for(let j=0;j<chart.length;j++)if(!(u>>j&1)&&I.slice(0,k).every((v,z)=>M[F[z]][F[k]]<0||M[F[z]][F[k]]===(chart[j]>>v&1))){
   I[k]=j;if(rec(k+1,u|1<<j))return true;
  }return false;
 }return rec(0,0);
}
const spec=exc.filter(A=>key(A)==='1,0');
assert.deepEqual(spec,[[112,176,448,448,259,259,13,14,60],[112,336,224,448,131,261,15,28,42]]);
assert.deepEqual(W,[56,112,224,193,131,7,14,28]);
let local=0,nall=0,stats={};const seeds=[];
for(let i=0;i<spec.length;i++)for(let j=0;j<spec.length;j++){
 const U=spec[i],V=spec[j],a=slots(U,4)[0],b=slots(V,4)[0],I=pos(U[a]),J=pos(V[b]);const total=14;
 for(const Q of perms(J)){
  nall++;
  const M=Array.from({length:total},(_,k)=>Array.from({length:total},(_,l)=>k===l?0:-1));
  const c=U.map((_,k)=>k===a?1:2+k-Number(k>a));
  const d=V.map((_,k)=>k===b?0:Q.includes(k)?c[I[Q.indexOf(k)]]:-1);
  let m=10;for(let k=0;k<9;k++)if(d[k]<0)d[k]=m++;
  let ok=true;
  function e(u,v,w){if(M[u][v]>=0&&M[u][v]!==w)ok=false;M[u][v]=M[v][u]=w;}
  for(const [p,z,T] of [[0,c,U],[1,d,V]]){
   for(let k=0;k<total;k++)if(k!==p)e(p,k,Number(z.includes(k)));
   for(let k=0;k<9;k++)for(let l=k+1;l<9;l++)e(z[k],z[l],T[k]>>l&1);
  }
  if(!ok)throw Error();
  if(P(total).slice(2).every(x=>fit(M,x,W))){
   local++;stats[i+','+j]=(stats[i+','+j]??0)+1;
   let N=Array.from({length:16},(_,i)=>Array.from({length:16},(_,j)=>i===j?0:-1));
   const k=i=>i<2?i:i+2;
   for(let i=0;i<14;i++)for(let j=0;j<14;j++)N[k(i)][k(j)]=M[i][j];
   for(const i of [0,1])for(const j of [2,3])N[i][j]=N[j][i]=0;
   N[2][3]=N[3][2]=1;
   seeds.push(N);
  }
 }
}
console.log({local,nall,stats});

assert.deepEqual(exc.filter(A=>key(A)==='0,1'),[[112,336,224,384,131,261,7,28,42]]);
function canonSeeds(S){
 const seen=new Map(),out=[];
 for(const z of S){
  const {g,all}=z, n=all.length, M=all.map(i=>all.map(j=>g[i][j]));
  let col=all.map((x,i)=>i<4?i:4);
  while(true){
   const st=M.map((r,i)=>col[i]+"|"+[-1,0,1].map(k=>r.map((x,j)=>x===k?col[j]:-1).filter(j=>j>=0).sort((a,b)=>a-b).join(",")).join("|"));
   const u=[...new Set(st)].sort(), next=st.map(s=>u.indexOf(s));
   if(u.length===new Set(col).size){col=next;break;}col=next;
  }
  const k=col.slice().sort((a,b)=>a-b).join(",")+":"+M.map((r,i)=>col[i]+":"+[-1,0,1].map(q=>r.map((x,j)=>x===q?col[j]:-1).filter(j=>j>=0).sort((a,b)=>a-b).join(",")).join("|")).sort().join(";");
  if(!seen.has(k))seen.set(k,[]);
  const eq=seen.get(k).some(([N,c])=>{
   const cand=col.map((v,i)=>c.map((w,j)=>v===w?j:-1).filter(j=>j!==-1));
   const order=col.map((_,i)=>i).sort((i,j)=>cand[i].length-cand[j].length), mp=Array(n).fill(-1);
   function f(h,mask){
    if(h===n)return true;const u=order[h];
    for(const v of cand[u])if(!(mask>>v&1)&&order.slice(0,h).every(i=>M[u][i]===N[v][mp[i]])){mp[u]=v;if(f(h+1,mask|1<<v))return true;}return false;
   }
   return f(0,0);
  });
  if(!eq){seen.get(k).push([M,col]);out.push(M);}
 }
 return out;
}


const frameSeeds=canonSeeds(seeds.map(g=>({g,all:g.map((_,i)=>i)})));
console.log("rooted ternary canonical seeds",frameSeeds.length);

assert.equal(nall,96);assert.equal(local,96);assert.equal(frameSeeds.length,8);
function fano(){
 const lines=new Map();
 for(let a=1;a<=7;a++)for(let b=a+1;b<=7;b++){
  const x=[a,b,a^b].sort((a,b)=>a-b);lines.set(x.join(","),x);
 }
 const V=[...lines.values()].flatMap(L=>L.map(p=>[p,L]));
 return V.map(([p,L])=>V.map(([q,M])=>Number(!L.includes(q)&&!M.includes(p))));
}
const G0=fano(),tri=G0.slice(0,19).map(a=>a.slice(0,19));
assert.equal(G0.length,21);
assert(G0.every((row,i)=>row.reduce((sum,s)=>sum+s,0)===8&&fit(G0,i,W)));
for(const mode of [0,1]){
 const t=make();
 for(const M of frameSeeds)assert.equal(t.search(M,2,29,mode),null);
 assert.equal(t.stats.complete,0);assert.equal(t.stats.maxn,23);assert.equal(t.stats.cap,0);
 assert.equal(t.stats.nodes,mode===0?548638:333513);
 console.log('terminal search mode',mode,JSON.stringify(t.stats));
 const out=make().search(tri,0,21,mode,true);
 assert(out&&[false,true].some(flip=>out.A.every((a,i)=>G0.every((_,j)=>(a>>j&1)===G0[flip&&i>=19?39-i:i][flip&&j>=19?39-j:j]))));
 console.log('Fano flag positive completion passes mode',mode);
}
console.log('PASS no completion of disjoint low-high exceptional matching');
