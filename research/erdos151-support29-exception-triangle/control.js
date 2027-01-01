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
const todo=[8,9,10];let tableau={};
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


assert.deepEqual([8,9,10].map(f=>tableau[f].length),[7,49,189]);
const reduced={};
for(const f of [9,10])reduced[f]=tableau[f].filter(A=>!A.some((a,i)=>pop(a)===4&&A.some((b,j)=>i<j&&pop(b)===4&&pop(a&b)>=13-f)));
assert.deepEqual([9,10].map(f=>reduced[f].length),[46,121]);
const wrow=[56,112,224,193,131,7,14,28];
assert.deepEqual(tableau[8].filter(A=>A.every(x=>pop(x)===3)),[wrow]);
const join=(tab,T)=>{
const pc=x=>{let q=0;for(;x;x&=x-1)q++;return q;};
const pos=(x,n=12)=>Array.from({length:n},(_,i)=>i).filter(i=>x>>i&1);
const perm=A=>A.length?A.flatMap((x,i)=>perm(A.filter((_,j)=>j!==i)).map(z=>[x,...z])):[[]];
const deg=[[0,3,4],[3,0,2],[4,2,0]];
const L=[tab[9],tab[9],tab[10]];
const states=L.map((table,v)=>table.flatMap((A,i)=>{
 const n=A.length, J=[0,1,2].filter(x=>x!==v), d=A.map(pc);
 const ls=[];
 for(let x=0;x<n;x++)for(let y=0;y<n;y++)if(A[x]>>y&1&&d[x]===deg[v][J[0]]&&d[y]===deg[v][J[1]]&&d.every((k,t)=>t===x||t===y||k===3)){
  const slot=new Map([[J[0],x],[J[1],y]]);
  const rg=new Map(J.map(j=>[j,pos(A[slot.get(j)],n).filter(t=>t!==x&&t!==y)]));
  ls.push({A,i,slot,rg});
 }
 return ls;
}));
const trace={state:states.map(s=>s.length),aligned:0,degree:0,link:0};
const save=[];
const target=T.find(A=>A.every(v=>pc(v)===3));
function matchLocal(g,ns,u){
 const V=ns.filter(i=>g[u][i]===1);
 if(V.length>8)return false;
 const score=V.map(i=>V.filter(j=>g[i][j]>=0).length);
 const order=V.map((_,i)=>i).sort((a,b)=>score[b]-score[a]), map=V.map(()=>-1);
 function f(k,U){
  if(k===V.length)return true;
  const i=order[k];
  for(let t=0;t<8;t++)if(!(U>>t&1)){
   let ok=true;
   for(let j=0;j<k;j++){const q=order[j],r=g[V[i]][V[q]];if(r>=0&&(target[t]>>map[q]&1)!==r){ok=false;break;}}
   if(ok){map[i]=t;if(f(k+1,U|1<<t))return true;}
  }
  return false;
 }
 return f(0,0);
}
for(const a of states[0])for(const b of states[1])for(const c of states[2]){
 const S=[a,b,c];
 const rels=[[0,1],[0,2],[1,2]];
 for(const u of perm(b.rg.get(0)))for(const v of perm(c.rg.get(0)))for(const w of perm(c.rg.get(1))){
  const keys=[u,v,w], maps=S.map(({A},i)=>A.map((_,j)=>3+10*i+j));
  for(let i=0;i<3;i++)for(const [j,k] of S[i].slot)maps[i][k]=j;
  rels.forEach(([i,j],k)=>S[i].rg.get(j).forEach((x,q)=>{maps[j][keys[k][q]]=maps[i][x];}));
  const all=[...new Set(maps.flat())].sort((a,b)=>a-b),ord=all.filter(x=>x>=3);
  const g=Array.from({length:33},()=>new Int8Array(33).fill(-1));
  const put=(i,j,z)=>{if(g[i][j]>=0&&g[i][j]!==z)throw Error("inconsistent");g[i][j]=g[j][i]=z;};
  all.forEach(i=>put(i,i,0));
  for(let i=0;i<3;i++){
   for(const j of all)if(j!==i)put(i,j,Number(maps[i].includes(j)));
   for(let j=0;j<maps[i].length;j++)for(let k=j+1;k<maps[i].length;k++)put(maps[i][j],maps[i][k],S[i].A[j]>>k&1);
  }
  trace.aligned++;
  if(ord.some(i=>all.filter(x=>g[i][x]===1).length>8||all.some(j=>g[i][j]===1&&all.filter(x=>g[j][x]===1&&g[i][x]===1).length>3)))continue;
  trace.degree++;
  if(ord.some(u=>!matchLocal(g,all,u)))continue;
  trace.link++;
  save.push({g:g.map(x=>[...x]),all});
 }
}
return {trace,save};
};
const a=join(reduced,tableau[8]);
assert.deepEqual(a.trace,{state:[8,2,3],aligned:576,degree:576,link:576});

function canonSeeds(S){
 const seen=new Map(),out=[];
 for(const z of S){
  const {g,all}=z, n=all.length, M=all.map(i=>all.map(j=>g[i][j]));
  let col=all.map((x,i)=>i<3?i:3);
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

const seeds=canonSeeds(a.save);
assert.equal(seeds.length,16);assert(seeds.every(s=>s.length===19));
const make=()=>{
const W=[56,112,224,193,131,7,14,28];
const pop=x=>{let k=0;for(;x;x&=x-1)k++;return k;};
const first=x=>31-Math.clz32(x&-x);
const inds=x=>{const a=[];for(;x;x&=x-1)a.push(first(x));return a;};
const auto=[];
function autos(P,U){
 if(P.length===8){auto.push([...P]);return;}
 const i=P.length;
 for(let j=0;j<8;j++)if(!(U>>j&1)&&P.every((k,h)=>(W[i]>>h&1)===(W[j]>>k&1)))autos([...P,j],U|1<<j);
}
autos([],0);
const stats={nodes:0,complete:0,cap:0,maxn:0,local:0,states:0};
function search(M, fixed=3, goal=29, propagate=true){
 const A=M.map(r=>r.reduce((s,x,i)=>s|((x===1?1:0)<<i),0));
 const N=M.map(r=>r.reduce((s,x,i)=>s|((x===0?1:0)<<i),0));
 function rec(A,N,C){
  stats.nodes++; const n=A.length,all=(1<<n)-1;
  stats.maxn=Math.max(stats.maxn,n);
  const cap=i=>i<fixed?[9,9,10][i]:8;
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
   let ch=0, totalT=0;
   for(let i=0;i<n;i++){
    const d=pop(A[i]);if(d>cap(i))return null;
    if(propagate&&d===cap(i)){
     const add=all&~(N[i]|A[i]);for(const j of inds(add)){N[i]|=1<<j;N[j]|=1<<i;ch++;}
    }
   }
   for(let i=0;i<n;i++)for(const j of inds(A[i]&~((1<<(i+1))-1))){
    let V=A[i]&A[j],m=pop(V),def=i<fixed&&j<fixed?[[0,3,4],[3,0,2],[4,2,0]][i][j]:3;
    if(m>def||inds(V).some(k=>A[k]&V))return null;
    const cmax=all&~(N[i]|N[j]);
    if(propagate&&(C>>i&1||C>>j&1||pop(A[i])===cap(i)||pop(A[j])===cap(j))&&pop(cmax)<def)return null;
    if(propagate&&m===def){
     for(const k of inds(A[i]&cmax&~A[j])){let x=put(j,k,0);if(x<0)return null;ch+=x;}
     for(const k of inds(A[j]&cmax&~A[i])){let x=put(i,k,0);if(x<0)return null;ch+=x;}
    }else if(propagate&&(C>>i&1||C>>j&1||pop(A[i])===cap(i)||pop(A[j])===cap(j))&&pop(cmax)===def){
     for(const k of inds(cmax)){let x=put(i,k,1);if(x<0)return null;ch+=x;x=put(j,k,1);if(x<0)return null;ch+=x;}
    }
   }
   if(!ch)break;
  }
  const todo=inds(all&~C).sort((a,b)=>pop(A[b])-pop(A[a]));
  if(!todo.length){stats.complete++;return n===goal?{A,N}:null;}
  const v=todo[0],K=inds(A[v]).sort((i,j)=>pop((A[j]|N[j])&A[v])-pop((A[i]|N[i])&A[v])),Uset=inds(all&~(A[v]|N[v]|C));
  const chart=Array(8).fill(-1),assign=[];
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
    for(let i=0;i<8;i++){if(!edge(v,chart[i],1))return null;for(let j=i+1;j<8;j++)if(!edge(chart[i],chart[j],W[i]>>j&1))return null;}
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
    const todos=inds(255^used).sort((i,j)=>pop(W[j]&used)-pop(W[i]&used));
    return fill(todos,0,0,0);
   }
   for(const s of inds(255^used))if(chart.every((u,t)=>u<0||compatible(K[k],u,W[s]>>t&1))){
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
console.log("terminal chart amalgam",JSON.stringify(a.trace),"distinct 19-vertex seeds",seeds.length);
for(const propagate of [true,false]){
 const r=make();
 for(const M of seeds)assert.equal(r.search(M,3,29,propagate),null);
 assert.equal(r.stats.nodes,propagate?10748:18491);
 assert.equal(r.stats.complete,0);assert.equal(r.stats.maxn,23);assert.equal(r.stats.cap,0);
 console.log(propagate?"with propagation":"without propagation",JSON.stringify(r.stats));
}

function fano(){
 const lines=new Map();
 for(let a=1;a<=7;a++)for(let b=a+1;b<=7;b++){
  const x=[a,b,a^b].sort((a,b)=>a-b);lines.set(x.join(","),x);
 }
 const V=[...lines.values()].flatMap(L=>L.map(p=>[p,L]));
 const G=V.map(([p,L])=>V.map(([q,M])=>Number(!L.includes(q)&&!M.includes(p))));
 return G;
}

const G0=fano(),nn=G0.length;
assert.equal(nn,21);
for(const a of G0)assert.equal(a.reduce((s,x)=>s+x,0),8);
let sy=0;
for(let u=0;u<nn;u++)for(let v=u+1;v<nn;v++)for(let w=v+1;w<nn;w++)for(let x=w+1;x<nn;x++){
 const S=[u,v,w,x];
 if(S.every(y=>S.reduce((s,z)=>s+G0[y][z],0)===2)&&G0.filter(z=>S.every(y=>z[y])).length>=2)sy++;
}
assert.equal(sy,42);
function checkWagner(M,R){
 const K=M[R].map((x,i)=>x?i:-1).filter(i=>i>=0);
 if(K.length!==8)return false;
 const used=[];
 function f(i,x){
  if(i===8)return true;
  for(let j=0;j<8;j++)if(!(x>>j&1)&&used.every((y,k)=>M[K[i]][K[k]]===(wrow[j]>>y&1))){
   used.push(j);if(f(i+1,x|1<<j))return true;used.pop();
  }
  return false;
 }
 return f(0,0);
}
assert(G0.every((_,i)=>checkWagner(G0,i)));
const out=make().search(G0.slice(0,19).map(a=>a.slice(0,19)),0,21,true);
assert(out&&[false,true].some(flip=>out.A.every((a,i)=>G0.every((_,j)=>(a>>j&1)===G0[flip&&i>=19?39-i:i][flip&&j>=19?39-j:j]))));
console.log("Fano flag positive completion and double-cone squares",sy);
console.log("PASS exact terminal; exceptional triangle excluded by combined argument");
