"use strict";
let cases=0, selection=0, inequalities=0;
for(let r=3;r<=15;r++)for(let S=r;S<=40;S++)for(let t=1;t*4<=S;t++){
 const q=Math.floor((r+1)/2), D=S+q+t,N=2*D+r-2,n=S+r+t+1,a=2*t-1;
 if(N!==2*n-4+(r%2)||D-1<t)throw Error("target");
 for(let h=r;h<=N;h++){
  const m=N-h;
  if(m>=4*t-1){
   if(m*(h+r-1)<=2*((r-1)*m+a*(h-r+1)))throw Error("large low side");
  }else if((D-a)*h<=(r-1)*(N-a))throw Error("small low side");
  selection++;
 }
 for(let k=1;k<=r;k++)for(let b=k;b<=S-(r-k);b++){
  if(2*(k*D-1)<=k*(2*b+2*r+2*t-(k+1)))throw Error("all Hall sizes");
  inequalities++;
 }
 cases++;
}
const keys=new Set(), triples=[];
for(let a=1;a<=8;a++)for(let b=a;b<=8;b++)for(let c=b;c<=8;c++)if(a+b+c===8){
 const A=Array.from({length:14},()=>[]);
 function arrow(v,w){A[v].push([w,1]);A[w].push([v,-1]);}
 arrow(0,1);arrow(1,2);let j=6;
 for(const [i,s] of [a,b,c].entries()){arrow(i+3,0);for(let k=0;k<s;k++)arrow(i+3,j++);}
 function E(v,p,sgn){return "("+A[v].filter(([w])=>w!==p).map(([w,e])=>(sgn*e===1?"+":"-")+E(w,v,sgn)).sort().join("")+")";}
 keys.add(A.flatMap((_,v)=>[E(v,-1,1),E(v,-1,-1)]).sort()[0]);
 const opp=Math.max(...A.flatMap(e=>[-1,1].flatMap(s=>e.some(([v,d])=>d===s&&A[v].length===1)?[e.filter(([,d])=>d===-s).length]:[])));
 if(j!==14||opp!==1)throw Error("literal max 1");
 triples.push([a,b,c]);
}
if(keys.size!==5||triples.length!==5)throw Error("class count");
console.log(JSON.stringify({cases,selection,inequalities,triples,scope:"five strict degree-one order-14 classes have 25-host proof"}));
