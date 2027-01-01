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
for(const A of ordinary){
 const c=A.map(pop),L=pos(c.reduce((s,x,i)=>s|(x===2?1<<i:0),0));
 if(!c.includes(4)&&L.length===4)assert(L.every(i=>L.filter(j=>A[i]>>j&1).length<=1));
}
const report=(()=>{

let leaves=0,rows=0;
const H=new Map(),ex=new Map();
for(let c=4;c<=8;c++){
 const groups=new Map();
 for(let a=0;a<ten.length;a++){
  const A=ten[a], ds=A.map(pop), h=ds.filter(v=>v===4).length,l=ds.filter(v=>v===2).length;
  if(h<3)continue;
  for(const C of masks(10,c)){
   if(pos(C).filter(i=>ds[i]===4).length<3)continue;
   const X=pos(C),D=A.map(x=>pop(x&C));
   const M=X.map(i=>X.reduce((v,j,k)=>v|((A[i]>>j&1)<<k),0));
   const [key,col]=colors(M);
   if(!groups.has(key))groups.set(key,[]);
   groups.get(key).push([a,X,D,col,ds,h,l]);
  }
 }
 for(const g of groups.values())for(let aa=0;aa<g.length;aa++)for(let bb=aa;bb<g.length;bb++){
  const [a,X,uD,uC,d1,h1,l1]=g[aa],[b,Y,vD,vC,d2,h2,l2]=g[bb],A=ten[a],B=ten[b];
  if((h1+h2)%2||(l1+l2)%2||h1+h2>20)continue;
  if(c===4&&(h1+h2>16))continue;
  const cand=X.map((i,k)=>Y.filter((j,z)=>uC[k]===vC[z]&&near.has([d1[i],d2[j],uD[i]].join(","))));
  if(cand.some(x=>!x.length))continue;
  const ix=X.map((_,i)=>i).sort((i,j)=>cand[i].length-cand[j].length), phi=Array(10).fill(-1);
  function match(s,used,P,p){
   if(p>3||p+c-s<Math.max(3,Math.ceil((h1+h2)/4)))return;
   if(s===c){
    leaves++;
    const D=pos(P).reduce((sum,i)=>sum+pop(A[i]&P),0)/2,q=h1+h2-2*p;
    if(p!==3||D<q/2||c<3*p-2*D||2*p>4*(10-c)||p===5&&c!==5)return;
    if(X.some(i=>!(P>>i&1)&&pop(A[i]&P)>1))return;
    if(X.some(i=>!allowedAt(A,B,phi,i,phi[i],P)))return;
    const cases=[];
    for(let r=0;r<=D-q/2;r++){
     if(q===0&&r>0&&r<3)continue;
     const HH=2*p+3*q/2+r;
     for(let L=HH;L>=2*(p+q+r)-D;L-=3)if(2*L>=2*(p+q+r)+l1+l2){
      const k=[p,q,r,D,c,HH,L].join(",");
      H.set(k,(H.get(k)||0)+1);cases.push([p,q,r,D,c,HH,L]);
     }
    }
    if(cases.length){rows++;if(!ex.has(p))ex.set(p,[]);ex.get(p).push([a,b,[...phi],P,cases]);}
    return;
   }
   const k=ix[s],u=X[k], high=d1[u]===4;
   for(const v of cand[k])if(!(used>>v&1)){
    const h=high&&d2[v]===4;
    if(h&&uD[u]!==2)continue;
    let ok=true;
    for(let i=0;i<s;i++)if((A[u]>>X[ix[i]]&1)!==(B[v]>>phi[X[ix[i]]]&1)){ok=false;break;}
    if(ok){phi[u]=v;match(s+1,used|(1<<v),P|(h?1<<u:0),p+Number(h));phi[u]=-1;}
   }
  }
  match(0,0,0,0);
 }
 console.log("done c",c,"rows so far",rows,"leaves",leaves);
}

return {rows,leaves,H:[...H],ex:[...ex]};
})();
assert.equal(report.rows,12471);
const keySet=new Set(report.H.map(a=>a[0]));
assert.deepEqual([...keySet].sort(),["3,0,0,2,5,6,6","3,2,0,2,5,9,9","3,2,1,2,5,10,10","3,4,0,2,5,12,12"]);
const result=(ex=>{
const aut=ten.map(A=>{
 const [_,c]=colors(A), n=A.length,V=A.map((_,i)=>i),P=Array(n).fill(-1),out=[];
 function f(i,B){
  if(i===n){out.push([...P]);return;}
  for(const j of V)if(c[i]===c[j]&&!(B>>j&1)){
   let ok=true;for(let h=0;h<i;h++)if((A[i]>>h&1)!==(A[j]>>P[h]&1)){ok=false;break;}
   if(ok){P[i]=j;f(i+1,B|1<<j);}
  }
 }
 f(0,0);return out;
});
const nf=aut.map(()=>new Map());
function norm(a,C){
 if(nf[a].has(C))return nf[a].get(C);
 let best=1024, ls=[];
 for(const P of aut[a]){
  const m=P.reduce((s,j,i)=>s|((C>>i&1)<<j),0);
  if(m<best){best=m;ls=[];}if(m===best)ls.push(P);
 }
 const ret=[best,ls];nf[a].set(C,ret);return ret;
}
const os=[];
for(const [p,arr] of ex){
 const seen=new Map();
 for(const [a,b,phi,P,cases] of arr){
  let C=0,D=0;
  for(let i=0;i<phi.length;i++)if(phi[i]>=0){C|=1<<i;D|=1<<phi[i];}
  const [L,S]=norm(a,C),[R,T]=norm(b,D);
  const ia=Array(10).fill(-1);let best=36**10;
  for(const s of S)for(const t of T){
   for(let i=0;i<phi.length;i++)if(phi[i]>=0)ia[s[i]]=t[phi[i]];
   const val=ia.reduce((u,x)=>11*u+(x+1),0);
   if(val<best)best=val;
  }
  const key=[a,b,L,R,best].join(',');
  if(!seen.has(key))seen.set(key,[a,b,phi,P,cases]);
 }
 os.push([p,[...seen.values()]]);
}
return {aut:Math.max(...aut.map(a=>a.length)),os};

})(report.ex);
assert.equal(result.os.length,1);
assert.equal(result.os[0][1].length,3511);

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
  if(matches)return;
  if(k===pairs.length){
   const stage=all.filter(u=>u!==e&&u!==f&&!(u<n&&(P>>u&1)));
   // Per chart vertex independently test ordinary link templates. No global consistency assumed.
   let force=0;
   for(const u of stage){
    const old=next;const fit=at(u);
    if(fit<0){if(next===old)return;force++;}
    if(force>rmax)return;
   }
   matches++;return;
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

const q0=result.os[0][1].filter(w=>w[4][0][1]===0);
const survivors=q0.filter(([a,b,phi,P])=>cross(ten[a],ten[b],phi,P,0));
assert.equal(survivors.length,3);
assert(survivors.every(([a,b])=>[ten[a],ten[b]].every(A=>A.map(pop).includes(2))));
console.log("p=3 rows",report.rows,"canonical",result.os[0][1].length,"q0 canonical",q0.length,"q0 cross survivors",survivors.length);
console.log("all three have low exceptional spokes; written terminals close all p=3");
