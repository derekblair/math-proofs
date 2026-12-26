'use strict';
const assert=require('node:assert/strict');
let seed=0x4d6f629b;
function rnd(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;}
let cases=0,replays=0,near=0,high=0,low=0,grids=0;
for(let n=2;n<=10;n++)for(let s=0;s<100;s++){
 const P=Array(n).fill(0),p=4+rnd()%91;for(let j=2;j<n;j++)for(let i=0;i<j;i++)if(rnd()%100<p)P[j]|=1<<i|P[i];
 const R=((1<<n)-1)^3,m=n-2;
 let N=0n,as=0n,bs=0n,cs=0n,ss=0n,ta=0n,tb=0n,a3=0n;
 function visit(S,k,a,b){
  if(!S){const A=BigInt(a??(m+1)),B=BigInt(b??(m+1)),C=A<B?A:B;N++;as+=A;bs+=B;cs+=C;ss+=C*(C+1n);ta+=C*(A-C);tb+=C*(B-C);a3+=A*(A+1n)*(A+2n);return;}
  for(let j=2;j<n;j++)if((S>>j&1)&&!(P[j]&S))visit(S^(1<<j),k+1,a??((P[j]&1)?k:null),b??((P[j]&2)?k:null));
 }
 visit(R,1,null,null);replays+=Number(N);
 const D1=N*BigInt(m+1),D2=D1*BigInt(m+2),D3=D2*BigInt(m+3),L=2n*D3,L2=L*L;
 const G=as*(L/D1),F=bs*(L/D1),M=cs*(L/D1),S=ss*(L2/(2n*D2)),T=ta*(L2/D2),U=tb*(L2/D2),A=S+U,B=S+T;
 assert(M<=F&&M<=G);assert(M*M<=2n*S);
 assert(A<=F*M&&B<=G*M);assert(4n*F*A>=2n*F*F*M+M*(F-M)**2n);assert(4n*G*B>=2n*G*G*M+M*(G-M)**2n);
 assert(a3*L**3n/D3<=6n*G**3n);assert(9n*T*T<=8n*G**3n*(G-M));assert(9n*U*U<=8n*F**3n*(F-M));
 for(const [f,g,x,y] of [[F,G,A,B],[G,F,B,A]])if(200n*g<=203n*f){
  near++;assert(y<2n*x);if(500n*M<=413n*f)low++;else high++;
 }
 cases++;
}
console.log(JSON.stringify({cases,exteriorOrders:replays,near,low,high},null,2));