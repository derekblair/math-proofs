"use strict";
const need=[0,1,2,4,6,8,10];
function parts(t,k,lo=1){
 if(!k)return t===0?[[]]:[];
 const result=[];
 for(let x=lo;x*k<=t;x++)for(const R of parts(t-x,k-1,x))result.push([x,...R]);
 return result;
}
function fits(a,p){
 for(const x of a.slice().reverse()){
  if(need[x]===undefined||need[x]>p)return false;
  p-=x;
 }return true;
}
const P=[];
for(let s=1;s<=4;s++){
 const a=parts(11-s,5);
 if(a.length===0||a.some(A=>!fits(A,10)))throw Error("boundary inward partition");
 P.push([s,a]);
}
if(parts(7,5).some(A=>!fits(A,7)))throw Error("s4 no-exit inward partition");
const invariant=[];
for(let b=7;b<=11;b++){
 const n=12,a=n-7,m=2*n-2-b,E=5*b-b*(b-1)/2;
 const X=m-Math.min(2,E);
 if(X<2*n-14||X-3<n-6||m-2*a!==12-b)throw Error("boundary seats");
 if(b<=9&&X-a-2<4)throw Error("four-leaf graft");
 if(b<=9){
  const k=n-6,E2=4*b-b*(b-1)/2,h=m-2*k+1;
  if(h!==11-b||b-Math.floor(E2/h)<6)throw Error("fallback");
 }
 if(b===7&&(m-2*(a+1)+1!==4||b-Math.floor(E/4)<4||m-Math.floor(E/3)<2))
 throw Error("two-center seats");
 invariant.push({b,m,E,X,graft:X-a-2,S:b-Math.floor(E/(m-2*a))});
}
if(invariant.map(({S})=>S).join(",")!=="5,5,6,8,11")throw Error("S sizes");
console.log(JSON.stringify({boundary:nBoundary(),invariant},null,2));
function nBoundary(){return P.map(([s,A])=>({s,partitions:A,threshold:10}));}
