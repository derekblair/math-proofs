"use strict";
// Exact continuum gap: at most three switches vs unrestricted four-survivor channel.
const F=2n**48n;
function fl(x,y){if(y<=0n)throw Error("den");const q=x/y;return x<0n && x%y!==0n?q-1n:q}
function ce(x,y){return -fl(-x,y)}
const rat=(a,b=1)=>{a=BigInt(a);b=BigInt(b);return [fl(a*F,b),ce(a*F,b)]};
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]];
const neg=a=>[-a[1],-a[0]];
const sub=(a,b)=>add(a,neg(b));
const mn=a=>a.reduce((s,t)=>s<t?s:t);
const mx=a=>a.reduce((s,t)=>s>t?s:t);
const mul=(a,b)=>{
 const v=a[0]*b[0],w=a[0]*b[1],x=a[1]*b[0],y=a[1]*b[1];
 let l=v<w?v:w,h=v>w?v:w;
 if(x<l)l=x;if(y<l)l=y;if(x>h)h=x;if(y>h)h=y;
 return [fl(l,F),ce(h,F)];
};
const sq=a=>{if(a[0]<=0n&&a[1]>=0n)return [0n,ce(mx(a.map(x=>x*x)),F)];const t=a.map(x=>x*x);return [fl(mn(t),F),ce(mx(t),F)]};
const div=(a,b)=>{if(b[0]<=0n)throw Error("denominator inconclusive");
  const p=a.flatMap(x=>b.map(y=>fl(x*F,y))),q=a.flatMap(x=>b.map(y=>ce(x*F,y)));
  return [mn(p),mx(q)];};
const z=rat(0),one=rat(1),two=rat(2),three=rat(3);
const sum=ar=>ar.reduce((a,b)=>add(a,b),z);
function ln_at(x,d) {
 const t=fl((x-d)*F,x+d),r=fl(t*t,F);
 let pow=t,a=0n;
 for(let i=0n;i<16n;i++){a+=fl(pow,2n*i+1n);pow=fl(pow*r,F);}
 return [2n*a,2n*a+200n];
}
const ln2=ln_at(2n,1n);
function logpoint(v){
 if(v<=0n)throw Error("cannot enclose log");
 let x=v,d=F,k=0n;
 while(x<d){x*=2n;k--;}
 while(x>=2n*d){d*=2n;k++;}
 const a=ln_at(x,d);
 return k>=0n?[a[0]+k*ln2[0],a[1]+k*ln2[1]]:[a[0]+k*ln2[1],a[1]+k*ln2[0]];
}
const ln=a=>[logpoint(a[0])[0],logpoint(a[1])[1]];
const jet=(a,b=z,c=z)=>[a,b,c];
const jsub=(a,b)=>a.map((x,i)=>sub(x,b[i]));
const jneg=a=>a.map(neg);
function jmul(a,b){return [
 mul(a[0],b[0]), add(mul(a[1],b[0]),mul(a[0],b[1])),
 sum([mul(a[2],b[0]),mul(two,mul(a[1],b[1])),mul(a[0],b[2])])
];}
const jprod=(...x)=>x.reduce(jmul);

const Zq=[601066433,202430237,29488813,151496712,704507,14813298];
const sizes=[2,4,4,2,2,2], reps=[0,1,2,3,5,6];
const rev4=i=>((i&1)<<3)|((i&2)<<1)|((i&4)>>1)|((i&8)>>3);
const group=Array.from({length:16},(_,i)=>reps.indexOf(Math.min(i,15-i,rev4(i),15-rev4(i))));
const qlog=group.map(a=>ln(rat(Zq[a],1e9*sizes[a])));
const fa=[1,1,2,6,24], terms=[];
for(let a=0;a<=4;a++)for(let b=0;b<=4-a;b++)for(let c=0;c<=4-a-b;c++){
 const d=4-a-b-c, y=parseInt("0".repeat(a)+"1".repeat(b)+"0".repeat(c)+"1".repeat(d),2);
 terms.push([y,24/(fa[a]*fa[b]*fa[c]*fa[d]),[a,b,c],[4-a,c+d,d]]);
}
function ipow(a,k){let r=one;while(k-->0)r=mul(r,a);return r}
function beta(a,b,I){return mul(ipow(I,a),ipow(sub(one,I),b));}
function bRange(a,b,I){
 if(!a&&!b)return one;
 const L=beta(a,b,[I[0],I[0]]),U=beta(a,b,[I[1],I[1]]);
 let h=mx([L[1],U[1]]);
 if(a&&b){
   const c=rat(a,a+b);
   if(I[0]<=c[1]&&c[0]<=I[1])h=mx([h,beta(a,b,c)[1]]);
 }
 return [mn([L[0],U[0]]),h];
}
function bPair(a,b,I){
 const v=bRange(a,b,I);
 let d=z;
 if(a)d=mul(rat(a),bRange(a-1,b,I));
 if(b)d=sub(d,mul(rat(b),bRange(a,b-1,I)));
 return [v,d];
}
const tableCache=new Map();
function tv(I){
 const key=I.join(':');const old=tableCache.get(key); if(old)return old;
 const v=Array.from({length:5},()=>[]);
 for(let a=0;a<=4;a++)for(let b=0;b<=4-a;b++)v[a][b]=bPair(a,b,I);
 if(tableCache.size<100000)tableCache.set(key,v);
 return v;
}
function getP(A,full=false){
 const T=A.map(tv), c=Array(16).fill(z), d=Array.from({length:16},()=>Array(3).fill(z));
 for(const [y,m,j,k] of terms){
  let c0=T[0][j[0]][k[0]],c1=T[1][j[1]][k[1]],c2=T[2][j[2]][k[2]];
  const f=rat(m), u=mul(f,mul(c1[0],c2[0]));
  c[y]=add(c[y],mul(c0[0],u));
  if(full){
   d[y][0]=add(d[y][0],mul(c0[1],u));
   d[y][1]=add(d[y][1],mul(f,mul(mul(c0[0],c1[1]),c2[0])));
   d[y][2]=add(d[y][2],mul(f,mul(mul(c0[0],c1[0]),c2[1])));
  }
 }
 return [c.map(x=>[mx([x[0],0n]),mn([x[1],F])]),d];
}
function phi(x,j){return mul([x,x],sub(logpoint(x),qlog[j]));}
function bound(B){
 const mid=B.map(x=>(x[0]+x[1])/2n), rad=mid.map((x,i)=>[B[i][0]-x,B[i][1]-x]);
 const [sP,sg]=getP(B,true);
 const fs=sP.map(([l,u],j)=>mx([l?phi(l,j)[1]:0n,u?phi(u,j)[1]:0n]));
 const cap=rat(120255,100000)[0];
 if(sum(fs.map(u=>[u,u]))[1]<cap)return true;
 const [sc]=getP(mid.map(x=>[x,x]));
 let c=z, g=[z,z,z];
 for(let j=0;j<16;j++){
   const [l,u]=sP[j];
   if(!u)continue;
   const v=mx([1n,(l+u)/2n]), s=sub(logpoint(v),qlog[j]), m=s[0]+F;
   const sl=[m,m];
   let up=mx([l?sub(phi(l,j),mul(sl,[l,l]))[1]:0n,sub(phi(u,j),mul(sl,[u,u]))[1]]);
   c=add(c,add([up,up],mul(sl,sc[j])));
   for(let i=0;i<3;i++)g[i]=add(g[i],mul(sl,sg[j][i]));
 }
 return add(c,sum(g.map((a,i)=>mul(a,rad[i]))))[1]<cap;
}
function certify(){
 const bd=Array.from({length:3},()=>[0n,F]);
 const todo=[[bd,0]];
 let nodes=0,peak=0,paired=0;
 while(todo.length){
  const [B,d]=todo.pop();nodes++;peak=Math.max(peak,d);
  if(d>60||nodes>1500000)throw Error("uncovered "+String(B)+" / "+nodes+" d "+d);
  // Reversal followed by complementation reverses the four lengths, preserving the radius.
  const dlow=mul(sub(one,B[0]),mul(sub(one,B[1]),sub(one,B[2])))[0];
  if(B[0][1]<dlow){paired++;continue;}
  if(bound(B))continue;
  const j=d%3, m=(B[j][0]+B[j][1])/2n;
  for(const x of [[B[j][0],m],[m,B[j][1]]]){
   const X=B.slice();X[j]=x;todo.push([X,d+1]);
  }
 }
 return {nodes,peak,paired};
}

function rProbs(x,d){
 const c=Array(16).fill(0n);
 for(const [y,m,j,k] of terms){
  const parts=[...j,k[2]];
  c[y]+=BigInt(m)*parts.reduce((a,v,i)=>a*BigInt(x[i])**BigInt(v),1n);
 }
 if(sum(c.map(x=>[x,x]))[0]!==BigInt(d)**4n)throw Error("primal row norm");
 return c.map(x=>rat(x,BigInt(d)**4n));
}
const weights=[534962,363729,10550,68793,21966];
const primal=[rProbs([80,0,0,0],80),rProbs([40,40,0,0],80),Array(16).fill(rat(1,16)),
 rProbs([26,27,27,0],80),rProbs([27,26,27,0],80)];
function orbitMean(p){return group.map((i,j)=>div(sum(p.filter((_,k)=>group[k]===i)),rat(sizes[i])));}
function ent(p){return neg(sum(p.map(x=>x[0]>0n?mul(x,ln(x)):x[1]===0n?z:(()=>{throw Error("uncertain positive")})())))}
function lower(){
 if(weights.reduce((a,b)=>a+b,0)!==1000000)throw Error("prior weights");
 const w=weights.map(x=>rat(x,1000000)), p=primal.map(orbitMean);
 const Q=group.map((_,j)=>sum(p.map((q,i)=>mul(q[j],w[i]))));
 const I=sub(ent(Q),sum(primal.map((q,i)=>mul(ent(q),w[i]))));
 const W=w[2], dd=rat(6,1000000),x=mul(W,dd);
 const lip=u=>mul(u,sub(add(one,ln(rat(15))),ln(u)));
 const err=add(lip(x),mul(W,lip(dd)));
 const L=sub(I,err);
 if(L[0]<=rat(12027,10000)[1])throw Error("strict primal lower failed");
 return {I:I.map(String),err:err.map(String),L:L.map(String)};
}

function literalRows(){
 const tests=[[8,0,0,0],[1,2,3,2],[4,4,0,0],[0,1,0,7],[2,2,2,2]];
 let checks=0;
 for(const x of tests){
  const word=x.flatMap((n,i)=>Array(n).fill(i%2));
  const freq=Array(16).fill(0n);
  for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let k=0;k<8;k++)for(let l=0;l<8;l++){
   const idx=[i,j,k,l].sort((a,b)=>a-b);
   const y=idx.reduce((z,j)=>2*z+word[j],0);freq[y]++;
  }
  const v=rProbs(x,8).map(y=>y[0]);
  if(v.some((t,j)=>t*4096n!==freq[j]*F))throw Error("literal sorted-cell enumeration");
  const B=x.map(BigInt);
  const [a,b,c]=[rat(B[0],8n), B[0]===8n?z:rat(B[1],8n-B[0]), B[0]+B[1]===8n?z:rat(B[2],8n-B[0]-B[1])];
  const [r]=getP([a,b,c]);
  if(r.some(([l,u],j)=>l>v[j]||u<v[j]))throw Error("cube pulls back to wrong row");
  checks+=16;
 }
 return checks;
}

if(Zq.reduce((a,b)=>a+b,0)!==1000000000||group.some(i=>i<0))throw Error('bad output probability');
console.log(JSON.stringify({literal:literalRows(),lower:lower(),upper:certify()}));
