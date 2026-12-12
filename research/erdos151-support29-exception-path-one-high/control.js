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
assert.deepEqual([9,10].map(f=>Math.max(...reduced[f].map(A=>A.filter(x=>pop(x)===4).length))),[3,5]);
const residues=reduced[9].filter(A=>A.filter(x=>pop(x)===4).length===3&&!A.some(x=>pop(x)===2)).map(A=>{
 const V=A.reduce((s,x,i)=>s|(pop(x)===4?1<<i:0),0);
 return pos(V).reduce((s,i)=>s+pop(A[i]&V),0)/2;
}).sort((a,b)=>a-b);
assert.deepEqual(residues,[0,1]);
let triple=0,fold=0,two=[];
for(const A of tableau[8]){
 const d=A.map(pop),lo=pos(d.reduce((s,x,i)=>s|(x===2?1<<i:0),0));
 const hi=d.reduce((s,x,i)=>s|(x===4?1<<i:0),0);
 assert(lo.length%2===0);
 for(const i of lo)for(const j of lo)for(const k of lo)if(i<j&&j<k&&new Set([A[i],A[j],A[k]]).size===3&&pop(A[i]|A[j]|A[k])===3)triple++;
 if(lo.length===4&&hi){
  const v=lo.filter(i=>pop(A[i]&hi)!==2);
  assert.equal(v.length,2);assert.equal(A[v[0]]&A[v[1]],0);fold++;
 }
 if(lo.length===4&&!hi){
  assert(lo.every(i=>lo.filter(j=>A[i]>>j&1).length<=1));
  two.push(lo.reduce((s,i)=>s+lo.filter(j=>A[i]>>j&1).length,0)/2);
 }
}
assert.equal(triple,0);assert(fold>0);assert.deepEqual(two.sort(),[0,2]);
console.log("adjacent protected-wing gate: degree nine",reduced[9].length,"degree ten",reduced[10].length);
console.log("degree-nine three-high zero-low induced high-edge counts",JSON.stringify(residues));
console.log("ordinary triple low-neighborhood obstruction and four-low controls: PASS");

const tripleHighShape=reduced[9].filter(A=>A.filter(x=>pop(x)===4).length===3).map(A=>{
 const H=A.reduce((m,x,i)=>m|(pop(x)===4?1<<i:0),0);
 return pos(H).reduce((s,i)=>s+pop(A[i]&H),0)/2;
}).sort((a,b)=>a-b);
assert.deepEqual(tripleHighShape,[0,0,1,1,1,1]);
const twin=[];
for(const f of [9,10]){
 let all=0, nonhigh=0;
 for(const A of reduced[f])for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
  const k=A.filter(x=>x===((1<<i)|(1<<j))).length;
  all=Math.max(all,k);
  if(pop(A[i])<4&&pop(A[j])<4)nonhigh=Math.max(nonhigh,k);
 }
 twin.push([all,nonhigh]);
}
assert.deepEqual(twin,[[2,1],[2,1]]);
let h4=0, midMatching=0;
for(const A of tableau[8]){
 const d=A.map(pop),L=pos(d.reduce((m,x,i)=>m|(x===2?1<<i:0),0)),H=d.reduce((m,x,i)=>m|(x===4?1<<i:0),0);
 if(L.length===2&&!H){
  const [i,j]=L, X=pos(A[i]),Y=pos(A[j]);
  assert.equal(A[i]&A[j],0);
  assert(X.every(x=>pop(A[x]&A[j])===1)&&Y.every(x=>pop(A[x]&A[i])===1));
  midMatching++;
 }
 if(L.length!==4||!H)continue;h4++;
 assert(L.every(i=>L.every(j=>!(A[i]>>j&1))));
 const N=L.filter(i=>pop(A[i]&H)!==2);
 assert.equal(N.length,2);
 const p=N.map(i=>{const B=pos(A[i]);assert.deepEqual(B.map(j=>d[j]).sort(),[3,4]);return B.find(j=>d[j]===3);});
 assert(p[0]!==p[1]&&(A[p[0]]>>p[1]&1));
}
assert.equal(h4,1);assert.equal(midMatching,1);
console.log("degree-nine three-high induced edges",JSON.stringify(tripleHighShape));
console.log("max repeated low slots [all, no high parent] at f9/f10",JSON.stringify(twin));
console.log("four-low/high independent low slots and adjacent mid partners; no-high two-low witness matching checked");
console.log("PASS local receipts for no-exception-high exclusion");

function sig(A,h,l){return A.filter(x=>pop(x)===4).length===h&&A.filter(x=>pop(x)===2).length===l;}
for(const f of [9,10]){
 let bound=0;
 for(const A of reduced[f])for(let i=0;i<A.length;i++)for(let j=0;j<A.length;j++)if(pop(A[i])===4&&pop(A[j])===2)
  bound=Math.max(bound,A.filter(x=>x===(1<<i|1<<j)).length);
 assert.equal(bound,1);
}
const mid3row=tableau[8].filter(A=>A.filter(x=>pop(x)===4).length===0&&A.filter(x=>pop(x)===2).length===4&&
 A.some((x,i)=>pop(x)===2&&A.some((y,j)=>pop(y)===2&&(x>>j&1))));
assert.deepEqual(mid3row,[[40,80,224,193,130,5,14,28]]);
const ar=mid3row[0];let lo=ar.map((_,i)=>i).filter(i=>pop(ar[i])===2),lm=lo.reduce((s,i)=>s|1<<i,0);
const mp=lo.map(i=>31-Math.clz32(ar[i]&~lm));
assert.equal(new Set(mp).size,4);
const wh=tableau[8].filter(A=>A.every(x=>pop(x)===3));
assert.deepEqual(wh,[[56,112,224,193,131,7,14,28]]);
const charts=[reduced[9].filter(A=>sig(A,1,0)),reduced[10].filter(A=>sig(A,1,1)),reduced[9].filter(A=>sig(A,0,1))];
const go=(charts)=>{
const pc=x=>{let c=0;for(;x;x&=x-1)c++;return c;};
const ps=(n)=>Array.from({length:n},(_,i)=>i);
const lk=(A,i)=>ps(A.length).filter(j=>A[i]>>j&1);
const perm=A=>A.length?A.flatMap((x,i)=>perm(A.filter((_,j)=>i!==j)).map(r=>[x,...r])):[[]];
const W=[56,112,224,193,131,7,14,28];
const st={B:0,fixed:0,joins:0,known:0,local:0};const out=[];
function local(M,P,u){
 const X=ps(M.length).filter(i=>M[u][i]===1).sort((i,j)=>P[j]-P[i]),m=[];
 if(X.length>8)return false;
 function f(k,b){if(k===X.length)return true;
  for(let t=0;t<8;t++)if(!(b>>t&1)&&m.every((w,j)=>M[X[k]][X[j]]<0||(W[t]>>w&1)===M[X[k]][X[j]])){
   m.push(t);if(f(k+1,b|1<<t))return true;m.pop();
  }return false;
 }return f(0,0);
}
for(const B of charts[1]){
 const bh=B.findIndex(x=>pc(x)===4),bl=B.findIndex(x=>pc(x)===2);
 if(B[bh]>>bl&1)continue;
 st.B++;
 const mb=B.map((_,i)=>i===bh?0:i===bl?2:3+i);
 for(const A of charts[0])for(const C of charts[2]){
  const a=A.findIndex(x=>pc(x)===4),c=C.findIndex(x=>pc(x)===2);
  for(const aa of perm(lk(A,a)))for(const cc of perm(lk(C,c))){
   st.fixed++;
   const ma=A.map((_,i)=>i===a?1:13+i), mc=C.map((_,i)=>i===c?1:22+i);
   lk(B,bh).forEach((i,j)=>ma[aa[j]]=mb[i]);
   lk(B,bl).forEach((i,j)=>mc[cc[j]]=mb[i]);
   const freeA=ps(A.length).filter(i=>ma[i]!==1&&!mb.includes(ma[i])),
         freeC=ps(C.length).filter(i=>mc[i]!==1&&!mb.includes(mc[i]));
   function visit(k,U){
    if(k===freeC.length){finish();return;}
    const i=freeC[k],keep=mc[i];
    visit(k+1,U);
    for(const j of freeA)if(!(U>>j&1)&&!mc.some((p,r)=>p!==1&&r!==i&&ma.includes(p)&&(C[i]>>r&1)!==(A[j]>>ma.indexOf(p)&1))){
     mc[i]=ma[j];visit(k+1,U|1<<j);mc[i]=keep;
    }
   }
   function finish(){
    st.joins++;
    const q=[...new Set([0,1,2,...ma,...mb,...mc])].sort((a,b)=>a-b), n=q.length;
    if(n>29)return;
    const M=Array.from({length:n},()=>new Int8Array(n).fill(-1));
    function put(i,j,t){if(M[i][j]>=0&&M[i][j]!==t)return false;M[i][j]=M[j][i]=t;return true;}
    for(let i=0;i<n;i++)put(i,i,0);
    for(const [u,X,F] of [[0,ma,A],[1,mb,B],[2,mc,C]]){
     const mp=X.map(v=>q.indexOf(v));
     for(let i=0;i<n;i++)if(i!==u&&!put(u,i,Number(mp.includes(i))))return;
     for(let i=0;i<X.length;i++)for(let j=i+1;j<X.length;j++)if(!put(mp[i],mp[j],F[i]>>j&1))return;
    }
    const degree=M.map(R=>R.filter(x=>x===1).length), D=M.map(R=>R.reduce((s,x,i)=>s|((x===1?1:0)<<i),0));
    if(degree.some((v,i)=>i>=3&&v>8)||M.some((R,i)=>R.some((r,j)=>r===1&&(i>=3||j>=3)&&pc(D[i]&D[j])>3)))return;
    st.known++;
    if(M.some((_,i)=>i>=3&&!local(M,degree,i)))return;
    st.local++;out.push(M.map(P=>[...P]));
   }
   visit(0,0);
  }
 }
}
return {st,out};
};
const {st,out}=go(charts);assert.deepEqual(st,{B:5,fixed:480,joins:15744,known:15744,local:5408});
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


const seeds=canonSeeds(out.map(g=>({g,all:g.map((_,i)=>i)})));
assert.equal(seeds.length,108);
assert.equal(Math.min(...seeds.map(x=>x.length)),19);
assert.equal(Math.max(...seeds.map(x=>x.length)),21);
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
  const cap=i=>i<fixed?[9,10,9][i]:8;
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
    let V=A[i]&A[j],m=pop(V),def=i<fixed&&j<fixed?[[0,4,0],[4,0,2],[0,2,0]][i][j]:3;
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

console.log("high-low path chart counts",JSON.stringify(st),"canonical",seeds.length);
for(const withPropagation of [true,false]){
 const r=make();for(const M of seeds)assert.equal(r.search(M,3,29,withPropagation),null);
 assert.equal(r.stats.nodes,withPropagation?19367:27279);assert.equal(r.stats.complete,0);
 assert.equal(r.stats.maxn,25);assert.equal(r.stats.cap,0);
 console.log(withPropagation?"with propagation":"without propagation",JSON.stringify(r.stats));
}

const a9=reduced[9].filter(A=>sig(A,3,0)&&A.some((v,i)=>pop(v)===4&&A.some((w,j)=>pop(w)===4&&(v>>j&1))));
assert.deepEqual(a9,[[240,176,448,448,259,259,13,15,60]]);
const A=a9[0];assert.equal(A[6]&~1,(1<<2)|(1<<3));assert.equal(A[1]&~(1<<7),(1<<4)|(1<<5));
const X=A.map((_,i)=>i).filter(i=>i!==7&&(A[0]>>i&1)&&!(A[8]>>i&1));
const Y=A.map((_,i)=>i).filter(i=>i!==0&&(A[7]>>i&1)&&!(A[8]>>i&1));
assert.deepEqual([X,Y],[[6],[1]]);
const ord2=tableau[8].filter(A=>sig(A,0,2));assert.deepEqual(ord2,[[168,112,224,65,130,7,14,21]]);
for(const i of [3,4]){const V=pos(ord2[0][i]);assert.equal(ord2[0][V[0]]&ord2[0][V[1]],1<<i);}
const hi2=tableau[8].filter(A=>sig(A,2,2));assert.equal(hi2.length,1);
const K=hi2[0],v=K.map((a,i)=>pop(a)===4?i:-1).filter(i=>i>=0);
const eq=pos(K[v[0]]&~K[v[1]]),ew=pos(K[v[1]]&~K[v[0]]);
assert(eq.length===2&&ew.length===2&&eq.every(i=>ew.every(j=>K[i]>>j&1)));
console.log("high-middle exact rows: A9 marking (6,1), joint witnesses and exclusive K2,2");

console.log("PASS one exceptional high on the induced path (low and mid)");
