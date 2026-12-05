
let seed=0x501fe2;
function rnd(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)/2**32}
const ri=n=>rnd()*n|0;
function build(a,b,c,bridge){
 const n=4+a+b+c,T=[a,a+1,a+2,a+3],D=Array.from({length:a},(_,i)=>i),N=Array.from({length:b},(_,i)=>a+4+i),U=Array.from({length:c},(_,i)=>a+4+b+i);
 const p=Array(n).fill(0),d=D.map(()=>ri(5)-1),u=U.map(()=>ri(5)-1),rho=.12+.8*rnd();
 for(let i=0;i<a;i++)for(let j=0;j<i;j++)if((d[j]===d[i]||d[j]===-1)&&rnd()<rho)p[D[i]]|=1<<D[j];
 for(let i=0;i<c;i++){
  for(let j=0;j<i;j++)if((u[j]===u[i]||u[i]===-1)&&rnd()<rho)p[U[i]]|=1<<U[j];
  for(let x of D)p[U[i]]|=1<<x;
  for(let x of N)if(bridge||rnd()<rho)p[U[i]]|=1<<x;
 }
 for(let i=0;i<b;i++){
  for(let j=0;j<i;j++)if(rnd()<rho)p[N[i]]|=1<<N[j];
  for(let x of D)if(bridge||rnd()<rho)p[N[i]]|=1<<x;
 }
 return {n,T,D,N,U,p,d,u,bridge};
}
function run(P){
 const {n,T,D,N,U,p,d,u,bridge}=P,M=(1<<n)-1,mem=new Float64Array(M+1),st=new Int32Array(M+1),pr=Int32Array.from(p),tab=Array.from({length:16},()=>Array(16));
 let state=0;
 function f(S){
  if(S===M)return 1;
  if(st[S]===state)return mem[S];
  let x=0;
  for(let i=0;i<n;i++)if(!(S>>i&1)&&!(pr[i]&~S))x+=f(S|1<<i);
  st[S]=state;mem[S]=x;return x;
 }
 function w(I,J){
  if(tab[I][J]!==undefined)return tab[I][J];
  pr.set(p);state++;
  for(let i=0;i<3;i++)pr[T[i+1]]|=1<<T[i];
  for(let i=0;i<D.length;i++)pr[T[d[i]>=0&&(I>>d[i]&1)?1:0]]|=1<<D[i];
  for(let i=0;i<U.length;i++)pr[U[i]]|=1<<T[u[i]>=0&&(J>>u[i]&1)?2:3];
  return tab[I][J]=f(0);
 }
 function original(){
  pr.set(p);state++;
  for(let i=0;i<D.length;i++)for(let j=0;j<4;j++)if(j!==d[i])pr[T[j]]|=1<<D[i];
  for(let i=0;i<U.length;i++)for(let j=0;j<4;j++)if(j!==u[i])pr[U[i]]|=1<<T[j];
  return f(0);
 }
 const c=w(0,0),L=T.map((_,i)=>w(1<<i,0)-c),R=T.map((_,j)=>w(0,1<<j)-c),K=T.map((_,i)=>T.map((_,j)=>w(1<<i,1<<j)-c-L[i]-R[j]));
 let comp=0;
 for(let J=0;J<16;J=J?J<<1:1)for(let I=1;I<16;I++)for(let H=1;H<I;H++)if(!(I&H)){
  if(BigInt(w(I,J)-w(0,J))*BigInt(w(H,J)-w(0,J))>=BigInt(w(0,J))**2n)throw {P,I,H,J};
  if(BigInt(w(J,I)-w(J,0))*BigInt(w(J,H)-w(J,0))>=BigInt(w(J,0))**2n)throw {P,I,H,J};
  comp+=2;
 }
 const maxGroup=Math.max(...T.map((_,i)=>d.filter(j=>i===j).length));
 if(K.some(row=>row.some(x=>x<0))||L.reduce((a,b)=>a+b)>maxGroup*c||R.some((x,j)=>K.reduce((sum,row)=>sum+row[j],0)>maxGroup*x))throw {P,c,L,R,K};
 let total=0,odds=Array(6).fill(0);
 for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(i!==j){
  const other=[0,1,2,3].filter(v=>v!==i&&v!==j);
  const ww=w(1<<i,1<<j);
  for(let o=0;o<2;o++){
   const word=[i,other[o],other[1-o],j];total+=ww;let k=0;
   for(let a=0;a<4;a++)for(let b=a+1;b<4;b++)odds[k++]+=ww*(word.indexOf(a)<word.indexOf(b));
  }
 }
 if(total!==original())throw {P,total,original:original()};
 const min=Math.max(...odds.map(x=>Math.min(x,total-x)))/total;
 if((maxGroup<=3||bridge)&&!odds.some(x=>3*x>total&&3*x<2*total))throw {P,total,odds};
 return {comp,maxGroup,min,total,odds,c,L,R,K};
}
let out={tests:0,bridge:0,mixed:0,comp:0,bounded:0,largest:0,best:1};
for(let i=0;i<500;i++){
 const P=build(2+ri(5),1+ri(3),2+ri(5),i%5===0);
 if(P.n>16)continue;
 const a=run(P);out.tests++;out.bridge+=P.bridge;out.mixed+=!P.bridge;out.comp+=a.comp;out.bounded+=a.maxGroup<=3;out.largest=Math.max(out.largest,P.n);out.best=Math.min(out.best,a.min);
}
const cx={n:8,T:[2,3,4,5],D:[0,1],N:[6],U:[7],p:[0,0,0,0,0,0,1,67],d:[1,3],u:[1],bridge:false};
const sx={n:12,T:[3,4,5,6],D:[0,1,2],N:[7,8,9],U:[10,11],p:[0,0,0,0,0,0,0,3,131,258,519,1927],d:[1,1,0],u:[3,-1],bridge:false};
const cov=run(cx),sw=run(sx);
if(cov.c!==11||cov.L[3]!==6||cov.R[1]!==9||cov.K[3][1]!==5||sw.L[0]!==112||sw.L[1]!==120||sw.K[0][3]!==70||sw.K[1][3]!==60)throw {cov,sw};
const small=[];for(let b=0;b<4;b++) {
 const p=[0,0,0,0,0,b&1?1:0,1|(b&2?1<<5:0)],P={n:7,T:[1,2,3,4],D:[0],N:[5],U:[6],p,d:[0],u:[3],bridge:false};
 const w=run(P);if(w.c*w.K[0][3]>w.L[0]*w.R[3])throw {P,w};small.push([w.c,w.L[0],w.R[3],w.K[0][3]]);
}
console.log(JSON.stringify({out,cov,sw,small}));
