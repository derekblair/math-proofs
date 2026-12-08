"use strict";
const run=()=>{
function opt(m){let cache=new Map();function go(c){if(cache.has(c))return cache.get(c);let z=0;for(let s of m)if((c|s)!==c)z=Math.max(z,1+go(c|s));cache.set(c,z);return z;}return [go(0),cache.size];}
function base(t){let es=[];for(let i=0;i<t;i++)for(let j=i+1;j<t;j++)es.push([i,j]);let out=[];
 for(let sub=0;sub<1<<es.length;sub++){let E=es.filter((_,j)=>sub&(1<<j)),d=Array(t).fill(0);for(let [x,y] of E){d[x]++;d[y]++;}if(d.every(x=>x>=2))out.push([t,E]);}return out;}
let bases=[...base(3),...base(4)],cases=0,states=0,maxBump=0;
for(let [t1,E1] of bases)for(let [t2,E2] of bases){
 let na=t1+E2.length,nb=E1.length+t2,A=Array(na).fill(0),B=Array(nb).fill(0);
 function link(i,j){A[i]|=1<<j;B[j]|=1<<i;}
 for(let i=0;i<E1.length;i++)for(let v of E1[i])link(v,i);
 for(let i=0;i<E2.length;i++)for(let v of E2[i])link(t1+i,E1.length+v);
 const [a0]=opt(A),[b0]=opt(B);if(a0!==t1+t2-2||b0!==a0)throw Error("disjoint value");
 for(let i=0;i<t1;i++)for(let j=0;j<t2;j++){
  let J=E1.length+j;link(i,J);
  const [a,x]=opt(A),[b,y]=opt(B);states+=x+y;cases++;
  if(a!==b||a+b>a0+b0+2)throw Error("bridge bound");
  maxBump=Math.max(maxBump,a+b-a0-b0);A[i]^=1<<J;B[J]^=1<<i;
 }
}
let exactShores=0;function inv(n){let t=1;while(t*(t-1)/2<n)t++;return t;}
for(let a=40;a<=150;a++)for(let b=40;b<=150;b++)if(3*a>=b&&3*b>=a){
 let t1=inv(b),t2=inv(a),e1=b-t2,e2=a-t1;
 if(e1<t1||e1>t1*(t1-1)/2||e2<t2||e2>t2*(t2-1)/2)throw Error("padding");
 exactShores++;
}
return {bases:bases.length,cases,states,maxBump,exactShores};
};
console.log(JSON.stringify(run()));
