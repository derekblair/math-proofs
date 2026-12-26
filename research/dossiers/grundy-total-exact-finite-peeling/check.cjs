"use strict";
const run=()=>{
const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
function rank(masks){let cache=new Map();function go(c){if(cache.has(c))return cache.get(c);let b=0;for(let m of masks)if((c|m)!==c)b=Math.max(b,1+go(c|m));cache.set(c,b);return b;}return[go(0),cache.size];}
const tri=r=>(r+1)*(r+2)/2;
let cases=0,states=0,eq=0,peels=0,nonempty=0,maxR=0;
function peel(rows,cols,i,r){
 let M=(1<<cols.length)-1,active=(1<<rows.length)-1;
 if(pop(rows[i])!==2)throw Error("seed");
 let gone=rows[i],acts=1;M^=gone;active^=1<<i;
 while(true){
  let leaf=rows.findIndex((x,j)=>(active&(1<<j))&&pop(x&M)===1);if(leaf<0)break;
  let b=rows[leaf]&M,twins=0;
  for(let j=0;j<rows.length;j++)if((active&(1<<j))&&(rows[j]&M)===b)twins|=1<<j;
  if(pop(twins)>acts+1)throw Error("multiplicity");
  active^=twins;M^=b;gone|=b;acts++;
 }
 if(acts>r||pop(gone)!==acts+1)throw Error("legal steps");
 let A=rows.filter((_,j)=>active&(1<<j)).map(x=>x&M),B=cols.filter((_,j)=>M&(1<<j)).map(x=>x&active);
 if([...A,...B].some(x=>pop(x)<2))throw Error("residual degree");
 let [s,z]=rank(A);states+=z;if(s+acts>r)throw Error("rank inequality");
 let deleted=rows.length+cols.length-A.length-B.length;
 if(deleted>tri(acts))throw Error("deletion cost");
 if(A.length){nonempty++;if(deleted+tri(s)>=tri(r))throw Error("strict residual");}
 peels++;
}
for(let n=2;n<=6;n++){
 const cols=Array.from({length:1<<n},(_,x)=>x).filter(x=>pop(x)>=2),F=[];
 function visit(k){
  if(k<cols.length){visit(k+1);if(F.every(z=>pop(z&cols[k])<=1)){F.push(cols[k]);visit(k+1);F.pop();}return;}
  let A=Array(n).fill(0);for(let j=0;j<F.length;j++)for(let i=0;i<n;i++)if(F[j]&(1<<i))A[i]|=1<<j;
  if(A.some(x=>pop(x)<2))return;
  let [r,as]=rank(A),[s,bs]=rank(F);if(r!==s)throw Error("side equality");states+=as+bs;
  let N=n+F.length;if(N>tri(r))throw Error("order cap");
  let isComplete=F.every(x=>pop(x)===2)&&F.length===n*(n-1)/2||A.every(x=>pop(x)===2)&&n===F.length*(F.length-1)/2;
  if((N===tri(r))!==isComplete)throw Error("equality class");
  if(N===tri(r))eq++;
  for(let i=0;i<n;i++)if(pop(A[i])===2)peel(A,F,i,r);
  for(let i=0;i<F.length;i++)if(pop(F[i])===2)peel(F,A,i,r);
  maxR=Math.max(r,maxR);cases++;
 }
 visit(0);
}
return {cases,states,eq,peels,nonempty,maxR};
};
console.log(JSON.stringify(run()));
