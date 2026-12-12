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
const todo=[8,10];let ten,ordinary;
for(const f of todo){
 if(!Number.isSafeInteger(f))continue;
 const types=[];
 let raw=0, counts=[0,0,0,0];
 const base=0;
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
 const catalogue=types.map(x=>x.L); if(f===8)ordinary=catalogue;else ten=catalogue; console.log('F-link types at degree',f,catalogue.length);
}

assert.equal(ordinary.length,7);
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
  if(d[i]===3){const v=pos(T[i]).map(k=>d[k]).sort();assert.deepEqual(v,[3,3,4]);}
 }
 for(let i=0;i<8;i++)for(let j=0;j<8;j++)if(i!==j&&!(T[i]>>j&1)){
  const k=[d[i],d[j],pop(T[i]&T[j])].join(',');
  if(!near.has(k))near.set(k,[]);
  near.get(k).push([T,i,j]);
 }
}
function allowedAt(A,B,phi,u,v,P){
 const jx=A[u],jy=B[v], d1=pop(jx), d2=pop(jy);
 const inv=Array(B.length).fill(-1);
 for(let i=0;i<A.length;i++)if(phi[i]>=0)inv[phi[i]]=i;
 const X=pos(jx),Y=pos(jy).map(z=>inv[z]>=0?inv[z]:12+z), common=X.filter(z=>Y.includes(z));
 const V=X.concat(Y.filter(z=>!X.includes(z)));
 const ex=near.get([d1,d2,common.length].join(','));if(!ex)return false;
 const at=(z,k)=>k===0?(z<12?z:-1):(z>=12?z-12:phi[z]);
 const known=(z,t)=>X.includes(z)&&X.includes(t)?A[at(z,0)]>>at(t,0)&1:
                       Y.includes(z)&&Y.includes(t)?B[at(z,1)]>>at(t,1)&1:null;
 const islow=(z)=>(z<A.length&&(P>>z&1))||((P>>u&1)&&common.includes(z));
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


assert.equal(ten.length,189);
assert(ordinary.every(A=>A.every(a=>A.filter(b=>a===b).length<3)));
assert.deepEqual(ordinary.filter(A=>A.map(pop).filter(d=>d===2).length===2&&A.map(pop).filter(d=>d===4).length===2).map(A=>{
 const h=pos(A.map(pop).reduce((m,d,i)=>m|(d===4?1<<i:0),0));
 const X=pos(A[h[0]]&~A[h[1]]),Y=pos(A[h[1]]&~A[h[0]]);
 return X.every(i=>Y.every(j=>A[i]>>j&1));
}),[true]);
const old=(()=>{
const hist=new Map(), out=[];let leaves=0;
for(let a=0;a<ten.length;a++)for(let b=a;b<ten.length;b++){
 const A=ten[a],B=ten[b], d1=A.map(pop),d2=B.map(pop), h1=d1.filter(z=>z===4).length,h2=d2.filter(z=>z===4).length,l1=d1.filter(z=>z===2).length,l2=d2.filter(z=>z===2).length;
 if(Math.min(h1,h2)<5||(h1+h2)%2||(l1+l2)%2)continue;
 for(let c=5;c<=5;c++)for(const C1 of masks(10,c)){
  if(pos(C1).filter(i=>d1[i]===4).length<5)continue;
  const X=pos(C1), D1=A.map(x=>pop(x&C1)); const sig=X.map(i=>D1[i]).sort().join("");
  for(const C2 of masks(10,c)){
   const Y=pos(C2),D2=B.map(x=>pop(x&C2));
   if(Y.filter(i=>d2[i]===4).length<5||Y.map(i=>D2[i]).sort().join("")!==sig)continue;
   const cand=X.map(i=>Y.filter(j=>D1[i]===D2[j]&&near.has([d1[i],d2[j],D1[i]].join(","))));
   if(cand.some(x=>!x.length))continue;
   const ix=X.map((_,i)=>i).sort((i,j)=>cand[i].length-cand[j].length);
   const phi=Array(10).fill(-1);
   function match(s,used,P){
    if(s===c){
     leaves++;const p=pop(P),D=pos(P).reduce((sum,i)=>sum+pop(A[i]&P),0)/2,q=h1+h2-2*p;
     if(p!==5||D<q/2||c<3*p-2*D||2*p>4*(10-c))return;
     if(X.some(i=>!(P>>i&1)&&pop(A[i]&P)>1))return;
     if(X.some(i=>!allowedAt(A,B,phi,i,phi[i],P)))return;
     const cases=[];
     for(let r=0;r<=D-q/2;r++){
      if(q===0&&r>0&&r<3)continue;
      const H=2*p+3*q/2+r;
      for(let L=H;L>=2*(p+q+r)-D;L-=3)if(2*L>=2*(p+q+r)+l1+l2){
       const k=[p,q,r,D,c,H,L].join(',');
       hist.set(k,(hist.get(k)||0)+1);cases.push([p,q,r,D,c,H,L]);
      }
     }
     if(cases.length)out.push([a,b,[...phi],P,cases]);
     return;
    }
    const k=ix[s],u=X[k];
    for(const v of cand[k])if(!(used>>v&1)){
     const ok=ix.slice(0,s).every(t=>((A[u]>>X[t])&1)===((B[v]>>phi[X[t]])&1));
     if(ok){phi[u]=v;match(s+1,used|(1<<v),P|((d1[u]===4&&d2[v]===4)?1<<u:0));phi[u]=-1;}
    }
   }
   match(0,0,0);
  }
 }
}
return {leaves,hist:[...hist],out};
})();
assert.equal(old.leaves,15500);assert.equal(old.out.length,15500);
const live=[];

function cross(A,B,phi,P,rmax){
 const n=A.length,m=B.length, e=n+m,f=e+1,N=f+1;
 const back=Array(m).fill(-1);
 for(let i=0;i<n;i++)if(phi[i]>=0)back[phi[i]]=i;
 const im=j=>back[j]<0?n+j:back[j];
 const left=pos((1<<n)-1).filter(i=>phi[i]<0);
 const right=pos((1<<m)-1).filter(i=>back[i]<0).map(im);
 const all=[...pos((1<<n)-1),...right,e,f];
 const g=Array.from({length:N},()=>new Int8Array(N).fill(-1));
 const put=(i,j,x)=>{if(g[i][j]>=0&&g[i][j]!==x)throw Error("inconsistent");g[i][j]=g[j][i]=x;};
 for(let i=0;i<N;i++)put(i,i,0);
 put(e,f,0);
 for(let i=0;i<n;i++){put(e,i,1);put(f,i,Number(phi[i]>=0));for(let j=i+1;j<n;j++)put(i,j,A[i]>>j&1);}
 for(let i=0;i<m;i++){
  if(back[i]<0){put(e,im(i),0);put(f,im(i),1);}
  for(let j=i+1;j<m;j++)put(im(i),im(j),B[i]>>j&1);
 }
 const pv=pos(P);
 const degree = new Map();
 for(let i=0;i<n;i++)degree.set(e*N+i,pop(A[i]));
 for(let i=0;i<m;i++)degree.set(f*N+im(i),pop(B[i]));
 const pairs=pv.map(i=>{
  const X=left.filter(j=>g[i][j]===1),Y=right.filter(j=>g[i][j]===1);
  if(X.length!==2||Y.length!==2)throw Error("P has two slots on each side");
  return X.flatMap(x=>Y.map(y=>[x,y]));
 });
 const choices=[6,7,9,11,13,14,15];
 let next=0,matches=0;
 function at(u){
  const V=all.filter(v=>g[u][v]===1);
  if(V.length>8)return -1;
  const Pspot=V.some(v=>v===e||v===f?degree.get(v*N+u)===4:false);
  // Slots for e,f and P have exact codegrees; G-neighbors outside their displayed charts are impossible.
  const D=V.map(v=>{
   if(v===e||v===f)return degree.get(v*N+u);
   if(v<n&&(P>>v&1))return all.filter(w=>g[v][w]===1&&g[u][w]===1).length;
   return 0;
  });
  for(const T of ordinary){
   const d=T.map(pop);
   if(Pspot&&d.every(i=>i!==4))continue;
   const allow=V.map((v,i)=>pos(255).filter(t=>!D[i]||D[i]===d[t]));
   if(allow.some(z=>!z.length))continue;
   const ord=V.map((_,i)=>i).sort((i,j)=>allow[i].length-allow[j].length), phi=Array(V.length).fill(-1);
   function fit(k,U){
    if(k===ord.length)return true;
    const i=ord[k],a=V[i];
    for(const t of allow[i])if(!(U>>t&1)){
     let good=true;
     for(let z=0;z<k;z++){const j=ord[z],v=g[a][V[j]];if(v>=0&&(T[t]>>phi[j]&1)!==v){good=false;break;}}
     if(good){phi[i]=t;if(fit(k+1,U|1<<t))return true;}
    }
    return false;
   }
   if(fit(0,0)){
    if(Pspot||d.every(i=>i!==4))return 0;
    // Test all no-high links before taking the positive minimum.
    next++;
   }
  }
  return -1;
 }
 // Find possible candidate options; unrestricted nonlisted cross edges remain unset.
 function rec(k){
  if(k===pairs.length){
   const stage=all.filter(u=>u!==e&&u!==f&&!(u<n&&(P>>u&1)));
   // Per chart vertex independently test ordinary link templates. No global consistency assumed.
   let force=0;
   for(const u of stage){
    const old=next;const fit=at(u);
    if(fit<0){if(next===old)return;force++;}
    if(force>rmax)return;
   }
   matches++;live.push({g:g.map(x=>[...x]),all,force});return;
  }
  const E=pairs[k];
  for(const m of choices){
   if(E.some(([u,v],i)=>g[u][v]>=0&&g[u][v]!==((m>>i)&1)))continue;
   const F=E.filter(([u,v])=>g[u][v]<0);
   for(const [u,v] of F){const i=E.findIndex(([a,b])=>a===u&&b===v);put(u,v,m>>i&1);}
   rec(k+1);
   for(const [u,v] of F)g[u][v]=g[v][u]=-1;
  }
 }
 rec(0);return matches;
}


function audit(z,S){
 const {g,all}=z,N=g.length,e=N-2,f=N-1, ord=all.filter(x=>x<e),P=421;
 const dspecial=new Map();
 for(const x of [e,f])for(const u of ord)if(g[x][u]===1)
  dspecial.set(x*N+u,g[x].reduce((r,v,j)=>r+Number(v===1&&g[u][j]===1),0));
 const ms=ord.map((u,i)=>ord.slice(i+1).filter(v=>g[u][v]<0).map(v=>[u,v])).flat();
 // The stage-one q=2 alignment has degree count H=17, L=17: all lows are bridges.
 let checked=0, local=0, rolesets=0, ac=0,survive=0;
 const role=new Array(N).fill(0);
 const specHigh=u=>[e,f].reduce((s,v)=>s+Number(dspecial.get(v*N+u)===4),0);
 const qs=ord.filter(u=>specHigh(u)===1),ps=ord.filter(u=>specHigh(u)===2),ns=ord.filter(u=>specHigh(u)===0);
 if(qs.length!==2||ps.length!==5)throw Error("role sizes");
 for(const u of [...ps,...qs,e,f])role[u]=1;
 const d=S.map(A=>A.map(pop));
 function enumerate(){
  checked++;
  const adj=g.map((row,u)=>all.filter(x=>row[x]===1));
  if(ord.some(u=>adj[u].length>8))return;
  const outside=adj.map((v,u)=>u===e||u===f||ps.includes(u)?0:8-v.length);
  const c=g.map((row,u)=>row.map((x,v)=>x===1?adj[u].filter(j=>g[v][j]===1).length:0));
  function domains(u){
   const A=adj[u],out=[];
   for(let t=0;t<S.length;t++){
    const deg=d[t], has=deg.includes(4);
    if(has!==!!role[u])continue;
    const T=S[t], cb=has?deg.reduce((m,v,i)=>m|(v===4?1<<i:0),0):0;
    const bridge=deg.map((dd,i)=>dd===2&&pop(T[i]&cb)===2);
    const C=A.map(v=>{
     const low=Math.max(2,c[u][v]),high=Math.min(4,c[u][v]+Math.min(outside[u],outside[v]));
     return deg.map((_,i)=>i).filter(i=>deg[i]>=low&&deg[i]<=high&&(deg[i]!==4||role[v]));
    });
    if(C.some(l=>!l.length))continue;
    const I=A.map((_,i)=>i).sort((i,j)=>C[i].length-C[j].length), map=Array(A.length).fill(-1);
    const seen=new Set();
    function f(k,U){
     if(k===I.length){
      // Every unknown neighbor is non-high; and a low exterior edge is a bridge from here.
      if(deg.some((x,i)=>!(U>>i&1)&&(x===4||x===2&&!bridge[i])))return;
      const out0=map.map(i=>2*deg[i]+Number(bridge[i]));
      const key=out0.join(",");if(!seen.has(key)){seen.add(key);out.push(out0);}return;
     }
     const i=I[k]; for(const j of C[i])if(!(U>>j&1)){
      let ok=true;
      for(let q=0;q<k;q++){const l=I[q];if((T[j]>>map[l]&1)!==g[A[i]][A[l]]){ok=false;break;}}
      if(ok){map[i]=j;f(k+1,U|1<<j);}
     }
    }f(0,0);
   }
   return out;
  }
  function solve(j,r){
   if(r===4){
    rolesets++;
    const dom=Array(N).fill(null);
    for(const u of ord){dom[u]=domains(u);if(!dom[u].length)return;}local++;
    const edges=ord.flatMap((u,i)=>ord.slice(i+1).filter(v=>g[u][v]===1).map(v=>[u,v,adj[u].indexOf(v),adj[v].indexOf(u)]));
    const ok=(x,y)=>Math.floor(x/2)===Math.floor(y/2)&&(x>=6||x===5||y===5);
    function propagate(R){
     while(true){
      let changed=false;
      for(const [u,v,i,j] of edges){
       const U=R[u].filter(a=>R[v].some(b=>ok(a[i],b[j])));
       if(!U.length)return false;
       const V=R[v].filter(b=>U.some(a=>ok(a[i],b[j])));
       if(!V.length)return false;
       if(U.length!==R[u].length||V.length!==R[v].length){R[u]=U;R[v]=V;changed=true;}
      }
      if(!changed)return true;
     }
    }
    function finish(R){
     if(!propagate(R))return false;
     const u=ord.filter(v=>R[v].length>1).sort((a,b)=>R[a].length-R[b].length)[0];
     if(u===undefined)return true;
     for(const a of R[u]){const S=[...R];S[u]=[a];if(finish(S))return true;}
     return false;
    }
    if(propagate(dom)){ac++;if(finish(dom))survive++;}
    return;
   }
   for(let i=j;i<=ns.length-(4-r);i++){role[ns[i]]=1;solve(i+1,r+1);role[ns[i]]=0;}
  }
  solve(0,0);
 }
 function fill(j){
  if(j===ms.length){enumerate();return;}
  const [u,v]=ms[j];
  for(let m=0;m<2;m++){g[u][v]=g[v][u]=m;fill(j+1);}
  g[u][v]=g[v][u]=-1;
 }
 fill(0);return {unknown:ms.length,checked,rolesets,local,ac,survive};
}

const seen=new Set(),stats={},layers=[];
function pentagonKey(A,B,phi,P){
 const pv=pos(P),sig=[];
 for(const z of pv)for(const next of pv.filter(i=>A[z]>>i&1)){
  const order=[z,next];
  while(order.length<5)order.push(pv.find(x=>!order.includes(x)&&(A[order[order.length-1]]>>x&1)));
  function keys(G,V){
   const O=G.map((_,i)=>i).filter(i=>!V.includes(i)).map(i=>[i,V.reduce((m,v,h)=>m|((G[i]>>v&1)<<h),0)]).sort((a,b)=>a[1]-b[1]);
   assert(O.every((x,i)=>pop(x[1])===2&&(i===0||O[i-1][1]<x[1])));
   return O.map(([i],x)=>O.slice(x+1).map(([j])=>G[i]>>j&1).join("")).join("");
  }
  sig.push(keys(A,order)+keys(B,order.map(x=>phi[x])));
 }
 assert.equal(sig.length,10);
 return sig.sort()[0];
}
for(const [a,b,phi,P,cases] of old.out){
 const A=ten[a],B=ten[b],key=pentagonKey(A,B,phi,P);
 if(seen.has(key))continue;
 seen.add(key);
 const n=cross(A,B,phi,P,Math.max(...cases.map(z=>z[2])));
 if(n){const q=cases[0][1];if(!stats[q])stats[q]=[0,0];stats[q][0]++;stats[q][1]+=n;
  if(q===2){assert.equal(n,1);assert.equal(live[0].force,4);layers.push(audit(live[0],ordinary));}
 }
 live.length=0;
}
assert.equal(seen.size,44);
assert.deepEqual(stats,{2:[1,1],10:[1,124]});
assert.deepEqual(layers,[{unknown:10,checked:1024,rolesets:15750,local:0,ac:0,survive:0}]);
console.log("overlap correspondences",old.leaves,"canonical",seen.size,"cross survivors",JSON.stringify(stats));
console.log("q=2 final gates",JSON.stringify(layers[0]));
console.log("PASS exact f10+f10 p=5 atlas and q=2 terminal; q=10 and p>=6 excluded by written proof");
