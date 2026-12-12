"use strict";
const pow=(a,b)=>BigInt(a)**BigInt(b);
const choose2=(a)=>a*(a-1)/2;
function data(n,j) {
 const N=choose2(n), u=choose2(n-j), v=choose2(j), s=j*(n-j);
 if(u+v+s!==N) throw Error("bad hypergeometric counts");
 const den=pow(u,u)*pow(v,v)*pow(s,s);
 return {u,v,s,den};
}
function cmpR(n,j,k) {
 const N=choose2(n), P=pow(N,N), r=data(n,j), z=data(n,k);
 // Compare exp(R_j) <= exp(R_k); never evaluate logs.
 const d=pow(P,z.s)*pow(z.den,r.s)-pow(P,r.s)*pow(r.den,z.s);
 return d<0n?-1:d>0n?1:0;
}
let ratio=0,derivative=0,words=0;
for(let n=2;n<=26;n++)for(let j=1;j<n;j++) {
 if(cmpR(n,Math.floor(n/2),j)>0) throw Error("balanced ratio loses");
 ratio++;
}
for(let n=4;n<=7;n++) {
 const N=choose2(n), A=choose2(n-2), a=n-2;
 if(pow(N,a*a)*pow(1,4)<pow(A,a*a)*pow(N,4))throw Error("derivative boundary fails");
 derivative++;
}
for(let n=2;n<=10;n++)for(let x=0;x<(1<<n);x++) {
 const pop=x.toString(2).replace(/0/g,"").length;
 let row=[0,0,0,0];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)row[2*((x>>i)&1)+((x>>j)&1)]++;
 const r=data(n,pop);
 if(row[0]!==r.u||row[3]!==r.v||row[1]+row[2]!==r.s)throw Error("row mismatch");
 const ascending=((1<<pop)-1)<<(n-pop);
 if(x===ascending&&row[2]!==0)throw Error("ascending did not coalesce");
 words++;
}
if(ratio!==325||derivative!==4||words!==2044)throw Error("coverage mismatch");
console.log(JSON.stringify({ratio,derivative,words}));