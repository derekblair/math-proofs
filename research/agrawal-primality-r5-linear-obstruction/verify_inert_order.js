"use strict";
// Exact Number arithmetic is guarded by 7*N*N <= 2^53-1.
function exactRun(N){
 if(N<3||7*N*N>Number.MAX_SAFE_INTEGER)throw Error("numeric safety");
 const f=new Uint32Array(N+2);for(let p=2;p*p<=N+1;p++)if(!f[p])
  for(let k=p*p;k<=N+1;k+=p)if(!f[k])f[k]=p;
 function fs(t){const a=[];while(t>1){const p=f[t]||t;a.push(p);do{t/=p;}while(t%p===0);}return a;}
 const norm=(x,q)=>{const z=x%q;return z<0?z+q:z;};
 const mul=([a,b],[c,d],q)=>[norm(a*c-5*b*d,q),(a*d+b*c+5*b*d)%q];
 const pow=(e,q,base=[0,1])=>{let a=base,z=[1,0];while(e){if(e%2)z=mul(z,a,q);e=Math.floor(e/2);if(e)a=mul(a,a,q);}return z;};
 const isOne=(e,q,a)=>{const p=pow(e,q,a);return p[0]===1&&p[1]===0;};
 const ord=(e,rs,q,a)=>{for(const r of rs)while(e%r===0&&isOne(e/r,q,a))e/=r;return e;};
 let count=0,closest=[],low=[],independent=0;
 for(let q=3;q<=N;q+=2){
  if(f[q]||(q%5!==2&&q%5!==3))continue;count++;
  const minus=fs(q-1),plus=fs(q+1);
  const Hm=ord(q-1,minus,q,[5%q,0]);
  const phiSquared=[4%q,(q-1)%q]; // (3-w)^2=4-w
  const Hp=ord(q+1,plus,q,phiSquared);
  const h=Hm*Hp;
  if(count%191===1){const u=ord((q-1)*(q+1),new Set([...minus,...plus]),q,[0,1]);if(h!==u)throw Error("period product");independent++;}
  const row=[q,h,Hm,Hp,h/q];if(h<q)low.push(row);
  if(closest.length<8||row[4]<closest[7][4]){closest.push(row);closest.sort((a,b)=>a[4]-b[4]);if(closest.length>8)closest.pop();}
 }
 return {N,count,independent,low,closest};
}
const N=Number(process.argv[2]||5000000);
if(!Number.isSafeInteger(N)||N>20000000)throw Error("unsupported sieve bound");
const result=exactRun(N);
console.log(JSON.stringify(result));
