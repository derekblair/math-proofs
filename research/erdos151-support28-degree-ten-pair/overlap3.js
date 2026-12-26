// Exact signed-overlap replay for order 62, support 28, degree excess 2.
// The small correspondence search is adapted from the earlier support-29 proof.
'use strict';
const assert=require('node:assert/strict');
const fs=require('node:fs');
const pop=x=>{let p=0;for(;x;x&=x-1)p++;return p;};
const pos=x=>Array.from({length:12},(_,i)=>i).filter(i=>x>>i&1);
function masks(n,k){const out=[];for(let i=0;i<1<<n;i++)if(pop(i)===k)out.push(i);return out;}
const types=(file,delta)=>JSON.parse(fs.readFileSync(file,'utf8')).types
 .filter(t=>t.maxThreshold==='inf'||t.maxThreshold>delta).map(t=>t.adj);
const ordinary=types(process.argv[2],4);
const ten=types(process.argv[3],0);
assert.equal(ordinary.length,7);
console.log('ordinary and exceptional chart counts',ordinary.length,ten.length);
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


assert.equal(ten.length,567);
for(const A of ordinary){
 const c=A.map(pop),L=pos(c.reduce((s,x,i)=>s|(x===2?1<<i:0),0));
 if(!c.includes(4)&&L.length===4)assert(L.every(i=>L.filter(j=>A[i]>>j&1).length<=1));
}
const report=(()=>{

let leaves=0,rows=0;
const H=new Map(),ex=new Map();
for(let c=5;c<=8;c++){
 const groups=new Map();
 for(let a=0;a<ten.length;a++){
  const A=ten[a], ds=A.map(pop), h=ds.filter(v=>v===4).length,l=ds.filter(v=>v===2).length;
  if(h<3)continue;
  for(const C of masks(10,c)){
   if(pos(C).filter(i=>ds[i]===4&&pop(A[i]&C)===2).length<3)continue;
   const X=pos(C),D=A.map(x=>pop(x&C));
   const M=X.map(i=>X.reduce((v,j,k)=>v|((A[i]>>j&1)<<k),0));
   const [key,col]=colors(M);
   if(!groups.has(key))groups.set(key,[]);
   groups.get(key).push([a,X,D,col,ds,h,l]);
  }
 }
 for(const g of groups.values())for(let aa=0;aa<g.length;aa++)for(let bb=aa;bb<g.length;bb++){
  const [a,X,uD,uC,d1,h1,l1]=g[aa],[b,Y,vD,vC,d2,h2,l2]=g[bb],A=ten[a],B=ten[b];
  if((h1+h2)%2||(l1+l2)%2||h1+h2>10)continue;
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

const keySet=new Set(report.H.map(a=>a[0]));
assert.equal(report.rows,45328);assert.equal(report.leaves,838067);
assert.deepEqual([...report.H].sort().map(x=>x[0]),[
 "3,0,0,2,5,6,6","3,2,0,2,5,9,9","3,2,1,2,5,10,10","3,4,0,2,5,12,12"]);
console.log("numeric rows",[...report.H].sort());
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

assert.equal(result.os[0][1].length,9747);
assert.equal(q0.length,396);assert.equal(survivors.length,7);
assert(survivors.every(([a,b])=>[ten[a],ten[b]].every(A=>A.map(pop).includes(2))));
console.log("all have low exception spokes?",survivors.every(([a,b])=>[ten[a],ten[b]].every(A=>A.map(pop).includes(2))));
console.log("p=3 rows",report.rows,"canonical",result.os[0][1].length,"q0 canonical",q0.length,"q0 cross survivors",survivors.length);
console.log("all seven have low exceptional spokes; written terminals close all p=3");
