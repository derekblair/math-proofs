'use strict';
const assert=require('node:assert/strict');
const pop=x=>{let p=0;for(;x;x&=x-1)p++;return p;};
function independent(A,m){return A.every((v,i)=>!(m>>i&1)||!(v&m));}
function masks(n,k){const out=[];for(let i=0;i<1<<n;i++)if(pop(i)===k)out.push(i);return out;}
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
const todo=[8,9];let nine,ordinary;
for(const f of todo){
 if(!Number.isSafeInteger(f))continue;
 const types=[];
 let raw=0, counts=[0,0,0,0];
 const base=f===8?0:f===9?0:f===10?-2:f===11?-2:-4;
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
 const catalogue=types.map(x=>x.L); if(f===8)ordinary=catalogue;else nine=catalogue; console.log('F-link types at degree',f,catalogue.length);
}

assert.equal(ordinary.length,7);assert.equal(nine.length,52);
const near=new Map();
for(const T of ordinary){
 const d=T.map(pop),lo=pos(d.reduce((m,x,i)=>m|(x===2?1<<i:0),0)),hi=pos(d.reduce((m,x,i)=>m|(x===4?1<<i:0),0));
 assert(lo.length%2===0);
 assert(hi.length===0||hi.length===2);
 if(hi.length){
  const [x,y]=hi;assert(!(T[x]>>y&1));assert.equal(pop(T[x]|T[y]),6);
  const mid=pos(T[x]&T[y]);assert.equal(mid.length,2);assert(mid.every(i=>d[i]===2));
  const X=pos(T[x]&~T[y]),Y=pos(T[y]&~T[x]);
  assert(X.every(i=>Y.some(j=>T[i]>>j&1)));assert(Y.every(i=>X.some(j=>T[i]>>j&1)));
  if(lo.length===4)assert(lo.every(i=>lo.every(j=>!(T[i]>>j&1))));
 }else if(lo.length===2){
  assert.equal(T[lo[0]]&T[lo[1]],0);assert(!(T[lo[0]]>>lo[1]&1));
 }
 for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)if(T[i]===T[j]){
  if(d[i]===2)assert(pos(T[i]).every(k=>d[k]===4));
  if(d[i]===3)assert(pos(T[i]).some(k=>d[k]===4));
 }
 for(let i=0;i<8;i++)for(let j=0;j<8;j++)if(i!==j&&!(T[i]>>j&1)){
  const k=[d[i],d[j],pop(T[i]&T[j])].join(',');
  if(!near.has(k))near.set(k,[]);
  near.get(k).push([T,i,j]);
 }
}
function allowedAt(A,B,phi,u,v,P){
 const jx=A[u],jy=B[v], d1=pop(jx), d2=pop(jy);
 const inv=Array(9).fill(-1);
 for(let i=0;i<9;i++)if(phi[i]>=0)inv[phi[i]]=i;
 const X=pos(jx),Y=pos(jy).map(z=>inv[z]>=0?inv[z]:9+z), common=X.filter(z=>Y.includes(z));
 const V=X.concat(Y.filter(z=>!X.includes(z)));
 const ex=near.get([d1,d2,common.length].join(','));if(!ex)return false;
 const at=(z,k)=>k===0?(z<9?z:-1):(z>=9?z-9:phi[z]);
 const known=(z,t)=>X.includes(z)&&X.includes(t)?A[at(z,0)]>>at(t,0)&1:
                       Y.includes(z)&&Y.includes(t)?B[at(z,1)]>>at(t,1)&1:null;
 const islow=(z)=>(z<9&&(P>>z&1))||((P>>u&1)&&common.includes(z));
 for(const [T,e,f] of ex){
  const m=Array(V.length).fill(-1),d=T.map(pop);
  const allowed=V.map(z=>pos((X.includes(z)?T[e]&~(1<<f):255^T[e])&(Y.includes(z)?T[f]&~(1<<e):255^T[f])&~((1<<e)|(1<<f))).filter(i=>!islow(z)||d[i]===2));
  const order=V.map((_,i)=>i).sort((a,b)=>allowed[a].length-allowed[b].length);
  function rec(q,used){
   if(q===V.length)return true;
   const vi=order[q];
   for(const i of allowed[vi])if(!(used>>i&1)){
    let ok=true;for(let k=0;k<q;k++){const vj=order[k], a=known(V[vi],V[vj]); if(a!==null&&(T[i]>>m[vj]&1)!==a){ok=false;break;}}
    if(ok){m[vi]=i;if(rec(q+1,used|(1<<i)))return true;}
   }
   return false;
  }
  if(rec(0,0))return true;
 }
 return false;
}
const hist=new Map(), examples={};let leaves=0,passes=0;
for(let a=0;a<nine.length;a++)for(let b=a;b<nine.length;b++){
 const A=nine[a],B=nine[b],d1=A.map(pop),d2=B.map(pop);
 const high1=d1.reduce((m,x,i)=>m|(x===4?1<<i:0),0),high2=d2.reduce((m,x,i)=>m|(x===4?1<<i:0),0);
 const h1=pop(high1),h2=pop(high2);
 if(h1<3||h2<3||(h1+h2)%2)continue;
 const H1=pos(high1).reduce((s,i)=>s+pop(A[i]&high1),0)/2;
 const H2=pos(high2).reduce((s,i)=>s+pop(B[i]&high2),0)/2;
 const l1=d1.filter(x=>x===2).length,l2=d2.filter(x=>x===2).length;
 if((l1+l2)%2)continue;
 for(const p of [3,4]){
  if(p>Math.min(h1,h2))continue;
  const q=h1+h2-2*p;
  for(let c=p;c<=7;c++)for(const C1 of masks(9,c)) {
   if(pop(C1&high1)<p)continue;
   const C=pos(C1), uD=A.map(x=>pop(x&C1));
   for(const C2 of masks(9,c)){
    if(pop(C2&high2)<p)continue;
    const Z=pos(C2),vD=B.map(x=>pop(x&C2));
    if(C.map(i=>uD[i]).sort().join("")!==Z.map(i=>vD[i]).sort().join(""))continue;
    const cand=C.map(i=>Z.filter(j=>uD[i]===vD[j]&&near.has([d1[i],d2[j],uD[i]].join(','))&&(!(d1[i]===4&&d2[j]===4)||uD[i]===2)));
    const ix=C.map((_,i)=>i).sort((a,b)=>cand[a].length-cand[b].length);
    const phi=Array(9).fill(-1);
    function match(s,used,P){
     if(pop(P)>p||pop(P)+C.length-s<p)return;
     if(s===C.length){
      leaves++;
      const D=pos(P).reduce((s,i)=>s+pop(A[i]&P),0)/2;
      if(D<q/2||c<3*p-2*D||D>H1||D>H2)return;
      if(C.some(x=>!(P>>x&1)&&pop(A[x]&P)>1))return;
      if(C.some(x=>!allowedAt(A,B,phi,x,phi[x],P)))return;
      for(let r=0;r<=D-q/2;r++){
       if(q===0&&r>0&&r<3)continue;
       const H=2*p+3*q/2+r;
       for(let L=H;L>=2*(p+q+r)-D;L-=3)if(2*L>=2*(p+q+r)+l1+l2){
        passes++;
        const key=[p,q,r,D,c,H,L].join(',');hist.set(key,(hist.get(key)||0)+1);
        if(!examples[key])examples[key]=[A,B,[...phi],P];
       }
      }
      return;
     }
     const at=ix[s],u=C[at];
     for(const v of cand[at])if(!(used>>v&1)){
      let ok=true; for(let k=0;k<s;k++){const z=C[ix[k]];if(((A[u]>>z)&1)!==((B[v]>>phi[z])&1)){ok=false;break;}}
      if(ok){phi[u]=v;match(s+1,used|1<<v,P|(d1[u]===4&&d2[v]===4?1<<u:0));phi[u]=-1;}
     }
    }
    match(0,0,0);
   }
  }
 }
}
assert.equal(leaves,2858);assert.equal(passes,40);
assert.deepEqual([...hist.entries()],[
 ["4,2,0,4,4,11,11",8],["4,2,0,4,4,11,8",8],["4,2,1,4,4,12,12",8],["4,2,2,4,4,13,13",8],["4,2,3,4,4,14,14",8]
]);
const template=nine.filter(A=>A.filter(x=>pop(x)===4).length===5);
assert.equal(template.length,1);
assert(nine.every(A=>A.filter(x=>pop(x)===4).length<=5));
const V=template[0],d=V.map(pop),hi=pos(d.reduce((m,x,i)=>m|(x===4?1<<i:0),0));
const lone=hi.filter(i=>hi.every(j=>!(V[i]>>j&1)));
assert.equal(lone.length,1); const u=lone[0],P=hi.filter(x=>x!==u);
assert(P.every(i=>P.filter(j=>V[i]>>j&1).length===2));
const mid=pos(511).filter(i=>!hi.includes(i));
const groups=new Map();
for(const m of mid) {
 assert.equal(d[m],3);assert(V[m]>>u&1);
 const pair=P.filter(i=>V[m]>>i&1);
 assert.equal(pair.length,2);assert(!(V[pair[0]]>>pair[1]&1));
 groups.set(pair.join(','),(groups.get(pair.join(','))||0)+1);
}
assert.deepEqual([...groups.values()],[2,2]);
for(const [a,b,phi,pp] of Object.values(examples)){
 assert.deepEqual(a,V); assert.deepEqual(b,V);
 assert.equal(pp,P.reduce((m,x)=>m|(1<<x),0));
 assert(phi.every((x,i)=>(x>=0)===P.includes(i)));
}
console.log('exact overlap leaves',leaves,'necessary placements',passes);
for(const [k,n] of hist)console.log(k,n);
console.log('sole exceptional template',V.join(','));
console.log('PASS support29 A2 overlap and final local twin inputs');
