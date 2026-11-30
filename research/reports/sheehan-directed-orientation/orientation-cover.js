"use strict";
const H=[0,1,2,3,4,5,6,7], F=[[0,2,5],[1,3,6,4,7]], H1=[0,2,1,3,4,5,6,7];
const gcd=(a,b)=>b?gcd(b,a%b):a;
const mod=(x,m)=>(x%m+m)%m;
const weights=new Map([["4,5",1],["2,5",1],["3,6",1]]);
function voltage(u,v){return (weights.get(u+","+v)??0)-(weights.get(v+","+u)??0)}
function successors(cycles,m,signs){
 const a=Array(8*m), key=(v,t)=>v*m+t;
 for(let i=0;i<cycles.length;i++){
  const c=cycles[i],s=signs[i];
  for(let j=0;j<c.length;j++){
   const u=c[j],v=c[mod(j+s,c.length)];
   for(let t=0;t<m;t++)a[key(u,t)]=key(v,mod(t+voltage(u,v),m));
  }
 }
 return a;
}
function listCycleLengths(p){
 const seen=new Set,lengths=[];
 for(let i=0;i<p.length;i++)if(!seen.has(i)){
  let j=i,c=0;do{if(j<0||j>=p.length||seen.has(j))throw Error("not a permutation");seen.add(j);j=p[j];c++;}while(i!==j);lengths.push(c);
 }
 return lengths;
}
function run(m){
 if(gcd(m,6)!==1)throw Error("voltage parameter");
 const h=successors([H],m,[1]),h1=successors([H1],m,[1]);
 if(String(listCycleLengths(h))!==String(8*m)||String(listCycleLengths(h1))!==String(8*m))throw Error("cycle lift");
 if(h.every((x,i)=>x===h1[i]))throw Error("same cycle");
 const reports=[];
 for(const a of [1,-1])for(const b of [1,-1]){
  const f=successors(F,m,[a,b]),inv=Array(8*m);
  f.forEach((y,x)=>inv[y]=x);
  const t=h.map(y=>inv[y]);
  const c=listCycleLengths(t),fl=listCycleLengths(f);
  if(String(c)!==String(8*m)||String(fl)!==[3*m,5*m].join())throw Error("orientation barrier");
  reports.push({signs:[a,b],cycle:c[0],net:1-a-b});
 }
 return reports;
}
const tested=[];for(let m=1;m<=149;m++)if(gcd(m,6)===1){run(m);tested.push(m);}
console.log({tested:tested.length,max:tested.at(-1),base:run(1)});
