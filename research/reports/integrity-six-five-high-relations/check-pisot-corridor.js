'use strict';
const Z=[0n,0n],O=[1n,0n],L=[0n,1n], neg=([a,b])=>[-a,-b],add=([a,b],[c,d])=>[a+c,b+d],mag=x=>x<0n?-x:x;
const mul=([a,b],[c,d],t)=>[a*c+b*d,a*d+b*c+t*b*d];
function pow(v,k,t){let r=O;while(k){if(k%2)r=mul(r,v,t);v=mul(v,v,t);k=Math.floor(k/2);}return r;}
const sg=x=>x<0n?-1:x>0n?1:0;
function exactSign([a,b],t){
 const x=2n*a+t*b,s=sg(x),j=sg(b);
 return !s||!j||s===j?sg(x||b):s*sg(x*x-(t*t+4n)*b*b);
}
function compact(terms,t){
 terms=terms.slice().sort((a,b)=>a[0]-b[0]);let U=0n,V=0n;
 for(const [_,[a,b]] of terms){U+=mag(a)+mag(b);V+=mag(a)+(t+1n)*mag(b);}
 let G=1;while(2n**BigInt(G)<=U*V)G++;
 let prev=terms[0]?.[0]??0,A=Z;
 for(const [e,c] of terms){const g=e-prev;if(g>=G&&exactSign(A,t))return exactSign(A,t);
   A=add(g>=G?Z:mul(A,pow(L,g,t),t),c);prev=e;
 }
 return exactSign(A,t);
}
let seed=1542648,r=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n};
const sq=n=>Array.from({length:n},(_,i)=>i),bit=i=>1n<<BigInt(i);
function block(type,t){
 let x=0,y=0,p=[];
 if(type===0||type===2){const n=type===0?t:t*t+1;p=sq(n).map(i=>(bit(i)-1n)&~1n);if(type===2)y=n-1;}
 else { for(const d of [t,t,(t-1)**2]){const k=p.length; for(let i=0;i<d;i++)p.push((bit(i)-1n)<<BigInt(k));} y=2*t-1; }
 return {p,x,y};
}
function count(p,extra=[]){
 const n=p.length,U=bit(n)-1n, row=p.slice(),memo=new Map([[U,1n]]);
 extra.forEach(([x,y])=>row[y]|=bit(x));
 function e(S){if(memo.has(S))return memo.get(S);let v=0n;
  for(let j=0;j<n;j++)if(!(S&bit(j))&&!(row[j]&~S))v+=e(S|bit(j));
  memo.set(S,v);return v;
 }return e(0n);
}
function matrix(B,e=[]){
 const {p,x,y}=B,n=p.length,f=sq(n).filter(v=>v!==x).map(v=>[x,v]),
 g=sq(n).filter(v=>v!==y).map(v=>[v,y]);
 return [count(p,e),count(p,e.concat(g)),count(p,e.concat(f)),count(p,e.concat(f,g))];
}
const MM=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
let local=0,windows=0,norm=0;
for(let t=2;t<=12;t++){
 const A=matrix(block(0,t)),B=matrix(block(1,t)),C=matrix(block(2,t)),D=MM(A,A);
 if(A.toString()!==[t,1,1,0].toString()||B.some((b,i)=>b!==B[3]*D[i]))throw Error('physical Pell scale');
 const w=BigInt(t*t);if(C.toString()!==[w+1n,w,1n,1n].toString()||C[0]+C[3]!==D[0]+D[3]||C[0]*C[3]-C[1]*C[2]!==1n||MM(A,C).toString()===MM(C,A).toString())throw Error('noncommuting physical Pell transfer');
 local+=3;
}
for(let trial=0;trial<150;trial++){
 const t=2+r(2),types=sq(2+r(4)).map(()=>r(3)),blocks=types.map(i=>block(i,t));
 let p=[],offset=[],prior=null;
 for(const B of blocks){const o=p.length;offset.push(o);for(let j=0;j<B.p.length;j++)p.push((B.p[j]<<BigInt(o))|(bit(o)-1n));
  if(prior!==null)p[o+B.x]&=~bit(prior);
  prior=o+B.y;
 }
 let f=[1n,0n,0n,1n];for(const B of blocks)f=MM(f,matrix(B));
 if(f[0]!==count(p))throw Error('joint total');
 const k=r(blocks.length-1),u=offset[k]+blocks[k].y,v=offset[k+1]+blocks[k+1].x;
 let G=[1n,0n,0n,1n];for(let i=0;i<blocks.length;i++){
   G=MM(G,matrix(blocks[i])); if(i===k)G=MM(G,[0n,0n,0n,1n]);
 }
 if(G[0]!==count(p,[[v,u]]))throw Error('queried bridge');
 windows++;
}
for(let j=0;j<2800;j++){
 const t=2n+BigInt(r(18)),K=2+r(8),terms=sq(K).map(()=>[r(340),[BigInt(r(300)-150),BigInt(r(300)-150)]]);
 // Force exact cancellation at a short initial gap on some tests.
 if(j%3===0)terms.push([1,O],[2,neg(L)]);
 const M=Math.max(...terms.map(x=>x[0]));
 const direct=terms.reduce((a,[e,c])=>add(a,mul(c,pow(L,M-e,t),t)),Z);
 if(exactSign(direct,t)!==compact(terms,t))throw Error('signed criterion '+j);
 norm++;
}
console.log({local,windows,norm});
