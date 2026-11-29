{
const d=8,n=1<<d,V=Array.from({length:n},(_,i)=>i);
function pop(x){let c=0;for(;x;x&=x-1)c++;return c;}
const parity=V.map(x=>pop(x)%2);
const neighbors=V.map(x=>Array.from({length:d},(_,j)=>x^(1<<j)));
const J=(x,y)=>pop(x&((x^y)-1))%2?-1:1;
function model(W) {
 const removed=new Set(W), U=V.filter(x=>!removed.has(x)), id=new Map(U.map((x,i)=>[x,i]));
 if(W.some(x=>neighbors[x].some(y=>removed.has(y))))throw Error("adjacent holes");
 const q=V.map(x=>neighbors[x].filter(y=>removed.has(y)).length);
 return {removed,U,id,q};
}
function syndrome(M,p) {
 const {U,id,q}=M, m=U.length,mod=x=>((x%p)+p)%p;
 const A=V.map(x=>{
  const row=new Uint8Array(m+n);
  if(id.has(x))row[id.get(x)]=mod(-2-q[x]%2);
  for(const y of neighbors[x])if(id.has(y))row[id.get(y)]=mod(J(x,y));
  row[m+x]=1;return row;
 });
 let r=0;const piv=[];
 for(let c=0;c<m;c++){
  let s=r;while(s<n&&!A[s][c])s++;if(s===n)continue;
  [A[r],A[s]]=[A[s],A[r]];
  const b=A[r],inv=Array.from({length:p},(_,i)=>i).find(i=>(i*b[c])%p===1);
  for(let k=c;k<b.length;k++)b[k]=(b[k]*inv)%p;
  for(let i=r+1;i<n;i++){
   const a=A[i], f=a[c];if(!f)continue;
   for(let j=c;j<a.length;j++)a[j]=(a[j]+p*p-f*b[j])%p;
  }
  piv.push(c);r++;
 }
 const zeros=A.slice(r);
 if(zeros.some(a=>a.slice(0,m).some(Boolean)))throw Error("row reduction");
 return {p,r,cols:V.map((x)=>zeros.map(a=>a[m+x])),A,piv};
}
function options(M,side,k){
 const own=M.U.filter(x=>parity[x]===side);
 const pressure=own.reduce((s,x)=>s+(M.q[x]>>1),0);
 const nH=128-own.length;
 const [count,odd]=k==="balanced"?[2,2-pressure/2]:nH===13?[3,0]:[1,pressure===6?1:0];
 if(!Number.isInteger(odd)||odd<0||odd>count)return {pressure,count:0,A:[]};
 const A=[];
 function choose(i,L,nOdd){
  if(L.length===count){if(nOdd===odd)A.push(L.slice());return;}
  for(let j=i;j<own.length;j++){
   const x=own[j],u=nOdd+(M.q[x]%2);
   if(u>odd||odd-u>count-L.length-1)continue;
   L.push(x);choose(j+1,L,u);L.pop();
  }
 }
 choose(0,[],0);return {pressure,count:A.length,A};
}
function control(){
 const W=[0,3,12,15,24,39,51].filter(x=>parity[x]===0);
 const M=model(W),s=V.map(x=>((x*173+x*x*17)%31)<15?-1:1);
 const f=x=>M.removed.has(x)?0:s[x];
 const b=V.map(x=>neighbors[x].reduce((t,y)=>t+J(x,y)*f(y),0)-(2+M.q[x]%2)*f(x));
 for(const p of [3,5,7]){
  const {cols}=syndrome(M,p);
  for(let j=0;j<cols[0].length;j++)
   if(V.reduce((v,x)=>v+b[x]*cols[x][j],0)%p)throw Error("image control failed");
 }
}
control();
const known=[0,3,5,6,26,44,63,73,87,92,98,113,143,153,161,170,180,196,210,231,248,251,253,254];

function solveFixed(M) {

 if(M.removed.size!==24)throw Error("need 24 holes");
 const evenHoles=[...M.removed].filter(x=>!parity[x]).length;
 if(![11,12,13].includes(evenHoles))throw Error("unexpected parity split");
 const mode=evenHoles===12?"balanced":"skew";
 const X=options(M,0,mode),Y=options(M,1,mode);
 if(mode==="balanced"&&[X.pressure,Y.pressure].some(q=>![0,2,4].includes(q)))
  throw Error("balanced profile has wrong pressure");
 if(mode==="skew"&&!(evenHoles===13?X.pressure===0&&[6,8].includes(Y.pressure):Y.pressure===0&&[6,8].includes(X.pressure)))
  throw Error("skew profile has wrong pressure");
 const data=[3,5,7].map(p=>syndrome(M,p));
 const sv2=syndrome(M,2);
 const halfRowSum=V.map(x=>{
   let t=neighbors[x].reduce((n,y)=>n+(M.id.has(y)?J(x,y):0),0);
   if(M.id.has(x))t-=2+M.q[x]%2;
   if(t%2)throw Error("row sum is not even");
   return t/2;
 });
 if(process.env.ONLY2)console.error('rankGF2',sv2.r);
 const rhs2=sv2.cols[0].map((_,j)=>V.reduce((n,x)=>n+sv2.cols[x][j]*halfRowSum[x],0)&1);
 const b=[data[1],data[2]].sort((a,b)=> Math.pow(a.p,M.U.length-a.r)-Math.pow(b.p,M.U.length-b.r))[0], p=b.p, {r,A,piv}=b,U=M.U,m=U.length;
 const free=Array.from({length:m},(_,i)=>i).filter(i=>!piv.includes(i));
 if(p**free.length>5000)throw Error("kernel too big for this local replay");
 const mod=x=>((x%p)+p)%p;
 function back(rhs,F){
  const out=new Uint8Array(m);
  for(const [j,i] of free.entries())out[i]=F[j]??0;
  for(let k=r-1;k>=0;k--){
   const row=A[k], l=piv[k];let x=rhs(k);
   for(let j=l+1;j<m;j++)x-=row[j]*out[j];
   out[l]=mod(x);
  }
  return out;
 }
 const mock=V.map(x=>M.removed.has(x)?0:(x*67+x*x*13)%11<5?1:-1);
 const rhs=V.map(v=>neighbors[v].reduce((s,z)=>s+J(v,z)*mock[z],0)-(2+M.q[v]%2)*mock[v]);
 const check=back(k=>V.reduce((s,v)=>s+A[k][m+v]*rhs[v],0),free.map(i=>mod(mock[U[i]])));
 if(U.some((v,i)=>check[i]!==mod(mock[v])))throw Error("back-substitution control");
 const support=new Set([...X.A,...Y.A].flat());
 const R=new Map([...support].map(x=>[x,back(k=>A[k][m+x],[])]));
 const shifts=[];
 for(let j=0;j<p**free.length;j++){
  let s=j;const F=free.map(()=>{const x=s%p;s=Math.floor(s/p);return x;});
  shifts.push(back(()=>0,F));
 }
 function key(a,s,neg){
  let K="";
  if(!process.env.OLD)for(let j=0;j<rhs2.length;j++){
    let t=neg?rhs2[j]:0;
    for(const x of a)t^=sv2.cols[x][j];
    K+=String.fromCharCode(48+t);
  }
  if(!process.env.ONLY2)for(const {p,cols} of data)for(let j=0;j<cols[0].length;j++){
   let v=0;for(let i=0;i<a.length;i++)v+=(s&(1<<i)?1:-1)*cols[a[i]][j];
   K+=String.fromCharCode(48+((neg?-v:v)+16*p)%p);
  }
  return K;
 }
 const table=new Map();
 for(const a of X.A)for(let s=0;s<(1<<a.length);s++){
  // Negating every spin changes neither signing nor solution, so fix this sign.
  if(!(s&1))continue;
  const z=key(a,s,false), list=table.get(z)??[];
  list.push([a,s]);table.set(z,list);
 }
 const stats={mode,pressure:[X.pressure,Y.pressure],positions:[X.count,Y.count],rank:b.r,p,nullity:free.length,
  syndromeCompatible:0,anomalyCompatible:0,signCompatible:0,actual:0,witness:null};
 const allF=new Int8Array(n);
 for(const y of Y.A)for(let ys=0;ys<(1<<y.length);ys++){
  for(const [x,xs] of table.get(key(y,ys,true))??[]){
   stats.syndromeCompatible++;
   const sites=x.concat(y),sgn=sites.map((_,k)=>((k<x.length?xs>>k:ys>>(k-x.length))&1)?1:-1);
   const columns=sites.map(p=>R.get(p)),ix=sites.map(v=>M.id.get(v));
   const required=sites.map((v,k)=>mod((M.q[v]%2?-1:1)*sgn[k]));
   function value(j,shift){
    let t=shift[j];
    for(let k=0;k<4;k++)t+=2*sgn[k]*columns[k][j];
    return mod(t);
   }
   for(const shift of shifts){
    if(ix.some((j,k)=>value(j,shift)!==required[k]))continue;
    stats.anomalyCompatible++;
    let okay=true;
    for(const [j,v] of U.entries()){
     const x=value(j,shift);
     if(x!==1&&x!==p-1){okay=false;break;}
     allF[v]=x===1?1:-1;
    }
    if(!okay)continue;
    stats.signCompatible++;
    if(V.some(v=>{
     const t=2+(M.q[v]%2)+(sites.includes(v)?(M.q[v]%2?-2:2):0);
     return neighbors[v].reduce((s,z)=>s+J(v,z)*allF[z],0)!==t*allF[v];
    }))continue;
    stats.actual++;
    if(!stats.witness)stats.witness={sites,spins:[...allF]};
   }
  }
 }
 return stats;
}


const fs=require("node:fs");
for(const x of fs.readFileSync(process.argv[2],"utf8").trim().split("\n")){
 const W=JSON.parse(x);
 console.log(JSON.stringify({W,...solveFixed(model(W))}));
}
}
