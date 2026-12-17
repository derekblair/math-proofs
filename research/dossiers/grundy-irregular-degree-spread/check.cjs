'use strict';
const ok=x=>{if(!x)throw Error('bound does not certify')};
function gcd(x,y){while(y){const r=x%y;x=y;y=r}return x<0n?-x:x}
function rat(x,y=1n){const g=gcd(x,y);return [x/g,y/g]}
const add=([a,b],[c,d])=>rat(a*d+b*c,b*d),mul=([a,b],[c,d])=>rat(a*c,b*d), sub=(x,[u,v])=>add(x,[-u,v]);
const tests=[[11,10,12,20],[5,4,19,28],[3,2,39,49],[2,1,163,174]],out=[];
for(const [num,den,start,tail] of tests){
 const m=BigInt(num),k=BigInt(den),T=BigInt(tail);
 let rows=0;
 for(let d=BigInt(start);d<T;d++){
   const D=m*d/k,N=d*(d-1n)+1n;
   let a=1n,b=1n;
   for(let i=1n;i<=d;i++){const t=i*(D-1n);a*=t;b*=t+1n}
   const p=b-a;ok(N*p*p+6n*p*b>=8n*b*b);rows++;
 }
 let H=rat(0n);for(let i=1n;i<=T;i++)H=add(H,rat(1n,i));
 const B=mul(mul(rat(T-1n,T),mul(H,rat(k,m))),sub(rat(1n),mul(H,rat(k,2n*m*T))));
 ok(B[0]>0n && B[0]**2n>8n*B[1]**2n);
 out.push({num,den,start,tail,rows})
}
const base=rat(3n*54n-9n,54n);
ok(base[0]**2n>8n*base[1]**2n);
console.log(JSON.stringify(out));
