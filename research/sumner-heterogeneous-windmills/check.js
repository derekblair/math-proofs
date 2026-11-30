"use strict";
const pop=n=>{let a=0;while(n){n&=n-1;a++;}return a;};
let vectors=0,subsets=0,selection=0;
for(let r=3;r<=7;r++){
 const a=Array(r).fill(1);
 function rec(i){
  if(i<r){for(let x=1;x<=4;x++){a[i]=x;rec(i+1);}return;}
  const S=a.reduce((x,y)=>x+y,0),D=S+Math.floor((r+1)/2)+1,N=2*D+r-2,n=S+r+2;
  if(N!==2*n-4+(r%2)||D<r+1)throw Error("parameters");
  for(let h=r;h<=N;h++){
   const m=N-h;
   if(m>=3){if(m*(h+r-1)<=2*((r-1)*m+h-r+1))throw Error("large low set");}
   else if((D-1)*h<=(r-1)*(N-1))throw Error("small low set");
   selection++;
  }
  for(let mask=1;mask<(1<<r);mask++){
   const k=pop(mask),b=a.reduce((s,v,j)=>s+((mask>>j&1)?v:0),0);
   if(2*(k*D-1)<=k*(2*b+2*r-(k-1)))throw Error("Hall subset");
   subsets++;
  }
  vectors++;
 }
 rec(0);
}
const tri=[];
for(let a=1;a<=9;a++)for(let b=a;b<=9;b++)for(let c=b;c<=9;c++)if(a+b+c===9)tri.push([a,b,c]);
const keys=new Set();
for(const s of tri){
 const A=Array.from({length:14},()=>[]);
 function edge(u,v){A[u].push([v,1]);A[v].push([u,-1]);}
 edge(0,1);let j=5;
 for(let i=0;i<3;i++){const c=2+i;edge(c,0);for(let k=0;k<s[i];k++)edge(c,j++);}
 const ds=A.flatMap(a=>[-1,1].flatMap(e=>a.some(([v,s])=>s===e&&A[v].length===1)?[a.filter(([,d])=>d!==e).length]:[]));
 if(j!==14||Math.max(...ds)!==3)throw Error("strict degree3 windmill");
 function C(v,p,e){return "("+A[v].filter(([w])=>w!==p).map(([w,s])=>(e*s===1?"+":"-")+C(w,v,e)).sort().join("")+")";}
 keys.add(A.flatMap((_,v)=>[C(v,-1,1),C(v,-1,-1)]).sort()[0]);
}
if(keys.size!==7||tri.length!==7)throw Error("order14 distinct");
console.log(JSON.stringify({vectors,subsets,selection,strictOrder14Bounds:{classes:keys.size,host:25,triples:tri}},null,2));
