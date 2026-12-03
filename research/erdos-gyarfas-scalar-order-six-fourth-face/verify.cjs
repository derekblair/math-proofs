'use strict';
const A=require('node:assert/strict');
let controls=0;
for(const p of [7,13,19,31,37,43,61,67,73,79,97]){
 const mod=a=>(a%p+p)%p, pow=(a,k)=>{let r=1;while(k--)r=mod(r*a);return r;};
 const inv=a=>pow(a,p-2), o=a=>{let b=a,k=1;while(b!==1){b=mod(a*b);k++;}return k;};
 const mul=([a,x],[b,y])=>[mod(a+x*b),mod(x*y)];
 const iv=([a,x])=>[mod(-a*inv(x)),inv(x)], eq=(x,y)=>x.join()===y.join();
 const c=(x,y)=>eq(mul(x,y),mul(y,x));
 for(let s=1;s<p;s++)if(o(s)===6){
  const X=[0,s],Y=[1,s];A(!c(X,Y));
  for(let z=1;z<p;z++)if([1,2,3,4,6].includes(o(z)))for(let w=0;w<p;w++){
   const Z=[w,z];controls++;
   if((!c(X,Z)&&z!==s)||(!c(Y,Z)&&z!==inv(s)))continue;
   let first,second;
   if(z===inv(s)){A(eq(Z,iv(X)));first=Y;second=mul(mul(Y,iv(X)),Z);}
   else {if(z===s)A(eq(Z,Y));else A(eq(Z,[0,1]));first=X;second=mul(mul(X,iv(Y)),iv(Z));}
   A(!c(first,second));A.equal(first[1],s);A([1,inv(s)].includes(second[1]));
  }
 }
}
console.log({controls});
