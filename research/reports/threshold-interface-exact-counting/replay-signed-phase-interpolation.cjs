'use strict';
console.log((() => {
const ok=(x,m)=>{if(!x)throw Error(m)};
const zero=()=>[0n,0n,0n,0n],one=()=>[1n,0n,0n,0n];
function mul(a,b) {
 const c=zero();
 for(let i=0;i<4;i++)for(let j=0;j<4;j++){
  const t=(i&1)+(j&1),s=(i>>1)+(j>>1);
  c[(t%2)+2*(s%2)]+=a[i]*b[j]*(t>=2?2n:1n)*(s>=2?-1n:1n);
 }return c;
}
const w=[[1n,1n,0n,0n],[1n,1n,0n,0n],[1n,-1n,0n,0n],[1n,-1n,0n,0n]],roots=[[1n,0n,0n,0n],[0n,0n,1n,0n],[-1n,0n,0n,0n],[0n,0n,-1n,0n]];
let exact=0,terms=0,numeric=0;
for(let n=1;n<=5;n++)for(let p=0;p<1<<n;p++){
 const z=zero();
 function rec(i,a) {
  if(i===n){a.forEach((v,j)=>z[j]+=v);terms++;return;}
  for(let j=0;j<4;j++)rec(i+1,mul(a,p>>i&1?mul(w[j],roots[j]):w[j]));
 }
 rec(0,one());let v=one();
 for(let i=0;i<n;i++)v=mul(v,p>>i&1?[0n,2n,0n,2n]:[4n,0n,0n,0n]);
 ok(z.every((a,i)=>a===v[i]),"exact midpoint interpolation");exact++;
}
for(let q=4;q<=128;q*=2)for(let j=0;j<=256;j++){
 const h=2*Math.PI/q,t=h*j/256,x=Math.sin(h-t)/Math.sin(h),y=Math.sin(t)/Math.sin(h),s=x+y;
 const P=[(s+1)*x/(2*s),(s+1)*y/(2*s),-(s-1)*x/(2*s),-(s-1)*y/(2*s)];
 ok(Math.abs(P.reduce((a,b)=>a+b,0)-1)<1e-12,"normalization");
 ok(Math.abs(P[0]-P[2]+(P[1]-P[3])*Math.cos(h)-Math.cos(t))<1e-12,"real");
 ok(Math.abs((P[1]-P[3])*Math.sin(h)-Math.sin(t))<1e-12,"imaginary");
 ok(P.reduce((a,b)=>a+Math.abs(b),0)<=1/Math.cos(h/2)+1e-12,"L1 upper");
 if(j===128)ok(Math.abs(P.reduce((a,b)=>a+Math.abs(b),0)-1/Math.cos(h/2))<1e-12,"midpoint tight");
 numeric++;
}
return {exact,terms,numeric};
})());
