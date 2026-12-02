'use strict';
// Small exact tests for learned reciprocal rank, rational volume marginals, and sign point location.
const fp=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(!b)throw Error('zero denominator');if(b<0n){a=-a;b=-b;}let x=a<0n?-a:a,y=b;while(y)[x,y]=[y,x%y];return [a/x,b/x];};
const fz=fp(0),fo=fp(1), ad=(a,b)=>fp(a[0]*b[1]+b[0]*a[1],a[1]*b[1]), ng=a=>[-a[0],a[1]], su=(a,b)=>ad(a,ng(b)), mu=(a,b)=>fp(a[0]*b[0],a[1]*b[1]), di=(a,b)=>fp(a[0]*b[1],a[1]*b[0]), sum=a=>a.reduce(ad,fz), dt=(a,b)=>sum(a.map((v,i)=>mu(v,b[i]))), eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const sg=a=>a[0]<0n?-1:a[0]>0n?1:0, ok=(x,s)=>{if(!x)throw Error(s);}, vec=(d,f)=>Array.from({length:d},(_,i)=>f(i)), abs=x=>x<0n?-x:x;
const tr=A=>vec(A[0].length,i=>A.map(x=>x[i])), mm=(A,B)=>{let T=tr(B);return A.map(x=>T.map(y=>dt(x,y)));};
function gauss(A,extra=[]){
 let B=A.map((r,i)=>r.concat(extra[i]??[])),d=fo,n=A.length;
 for(let j=0;j<n;j++){
  let h=B.findIndex((r,i)=>i>=j&&sg(r[j]));
  if(h<0)return {det:fz};
  if(h!==j){[B[h],B[j]]=[B[j],B[h]];d=ng(d);}
  const w=B[j][j];d=mu(d,w);B[j]=B[j].map(x=>di(x,w));
  for(let i=0;i<n;i++)if(i!==j&&sg(B[i][j])){let c=B[i][j];B[i]=B[i].map((x,k)=>su(x,mu(c,B[j][k])));}
 }
 return {det:d, out:B.map(z=>z.slice(n))};
}
const gram=C=>C.map(a=>C.map(b=>dt(a,b)));
const subs=(n,k,s=0)=>k===0?[[]]:vec(n-s-tk(k)+1,j=>j+s).flatMap(j=>subs(n,k-1,j+1).map(S=>[j,...S]));
function tk(k){return k;}
const det=A=>gauss(A).det;
const detGram=(C,J)=>det(gram(J.map(j=>C[j])));
const ident=n=>vec(n,i=>vec(n,j=>i===j?fo:fz));
let seed=807249;function rnd(n){seed=(1664525*seed+1013904223)>>>0;return seed%n;}
function signs(inps,d){
 const af=(v,x)=>ad(v[0],dt(v.slice(1),x));
 const counts=(forms,x)=>{let z=[0,0,0];for(const h of forms)++z[sg(af(h,x))+1];return z;};
 function build(forms,k) {
  if(k===0){const a={rep:[],count:counts(forms,[])};return {leaves:[a],locate:()=>a};}
  const H=forms.filter(f=>sg(f[k])).map(f=>f.slice(0,k).map(x=>di(ng(x),f[k]))), D=forms.filter(f=>!sg(f[k])).map(f=>f.slice(0,k));
  for(let i=0;i<H.length;i++)for(let j=0;j<i;j++)D.push(H[i].map((x,l)=>su(x,H[j][l])));
  const low=build(D,k-1), leaves=[];
  for(const L of low.leaves){
   const all=H.slice().sort((a,b)=>sg(su(af(a,L.rep),af(b,L.rep))));
   const ordered=all.filter((a,i)=>!i||!eq(af(a,L.rep),af(all[i-1],L.rep)));
   const values=ordered.map(a=>af(a,L.rep)), cells=[];
   function cell(t){const rep=[...L.rep,t],c={rep,count:counts(forms,rep)};leaves.push(c);cells.push(c);}
   if(!values.length)cell(fz);
   else{
    cell(su(values[0],fo));
    for(let i=0;i<values.length;i++){
     cell(values[i]);cell(i+1<values.length?di(ad(values[i],values[i+1]),fp(2)):ad(values[i],fo));
    }
   }
   L.ordered=ordered;L.cells=cells;
  }
  function locate(x){const u=x.slice(0,-1), t=x[k-1], L=low.locate(u), H=L.ordered;
   let a=0,b=H.length;while(a<b){let m=(a+b)>>1;if(sg(su(af(H[m],u),t))<0)a=m+1;else b=m;}
   return L.cells[2*a+Number(a<H.length&&eq(af(H[a],u),t))];
  }
  return {leaves,locate};
 }
 const root=build(inps,d);return {size:root.leaves.length, at:x=>root.locate(x).count, brute:x=>counts(inps,x)};
}
function sym(C,k){
 let P=ident(C.length), traces=[fz],ps=[P], e=[fo];
 for(let i=1;i<=k;i++){P=mm(P,C);ps.push(P);traces.push(sum(P.map((r,j)=>r[j])));e.push(di(sum(vec(i,t=>mu(t%2?ng(traces[t+1]):traces[t+1],e[i-t-1]))),fp(i)));}
 return {e,ps};
}
let volumes=0,marginals=0,queries=0,pivots=0,energies=0;
for(let q=0;q<36;q++){
 let d=2+rnd(3),n=d+rnd(2),k=1+rnd(d-1);
 const Y=vec(n,()=>vec(d,()=>fp(rnd(13)-6,1+rnd(4)))), C=mm(tr(Y),Y),{e,ps}=sym(C,k+1);
 if(!sg(e[k]))continue;
 const family=subs(n,k), ef=sum(family.map(J=>detGram(Y,J)));
 ok(eq(e[k],ef),'Cauchy Binet');
 for(let j=0;j<n;j++){
  const w=sum(family.filter(J=>J.includes(j)).map(J=>detGram(Y,J)));
  const est=sum(vec(k,l=>mu(l%2?ng(e[k-l-1]):e[k-l-1],dt(Y[j],ps[l].map(row=>dt(row,Y[j]))))));
  ok(eq(w,est),'Newton volume marginal');++marginals;
 }
 let expanded=fz;
 for(const J of family)if(sg(detGram(Y,J)))for(let j=0;j<n;j++)if(!J.includes(j))expanded=ad(expanded,detGram(Y,[...J,j]));
 ok(eq(expanded,mu(fp(k+1),e[k+1])),'volume residual identity');++volumes;
}
for(let q=0;q<22;q++){
 const d=1+q%3,n=3+rnd(4),A=vec(n,()=>vec(d+1,()=>fp(rnd(7)-3,1+rnd(3))));
 const H=signs(A,d);
 for(let i=0;i<35;i++){const x=vec(d,()=>fp(rnd(13)-6,1+rnd(7)));ok(String(H.at(x))===String(H.brute(x)),'arrangement');++queries;}
}
for(let q=0;q<30;q++){
 const p=2+q%5,n=3+q%4,R=vec(p,i=>vec(n,j=>BigInt(q%7?((i+j+2)+rnd(9))*(rnd(4)?1:-1):(i+1)*(j+1))));
 const A=R.map(r=>r.map(z=>fp(1,z))),I=[],J=[];
 while(true){
  const k=I.length, B=I.map(i=>J.map(j=>A[i][j])), inv=gauss(B,ident(k)).out;
  const D=(inv??[]).flat().reduce((g,a)=>g*a[1],1n),Xi=vec(p,i=>J.reduce((g,j)=>g*abs(R[i][j]),1n)),Yi=vec(n,j=>I.reduce((g,i)=>g*abs(R[i][j]),1n));
  const W=vec(p,i=>J.map(j=>fp(Xi[i],R[i][j]))),V=vec(n,j=>I.map(i=>fp(Yi[j],R[i][j]))), T=(inv??[]).map(row=>row.map(v=>mu(fp(D),v)));
  let next;
  for(let i=0;i<p;i++)for(let j=0;j<n;j++){
   const u=dt(W[i],T.map(row=>dt(row,V[j]))),den=D*Xi[i]*Yi[j];
   const residual=su(mu(fp(R[i][j]),u),fp(den));
   ok(residual[1]===1n&&eq(di(residual,fp(den)),su(mu(fp(R[i][j]),di(u,fp(den))),fo)),'integer clearing');
   ++energies;if(sg(residual)&&!next)next=[i,j];
  }
  if(!next)break;
  I.push(next[0]);J.push(next[1]);++pivots;
  ok(sg(det(I.map(i=>J.map(j=>A[i][j]))))!==0,'Schur rank growth');
 }
}
console.log({volumes,marginals,queries,pivots,energies});
