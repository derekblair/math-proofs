
function alphaTarget(a,target){
 const n=a.length,full=(1<<n)-1;
 if(2*(n-1)<target)return n;
 const conflicts=Array(n).fill(0),span=target+1;
 for(let y=1;y<n;y++){
  const memo=new Int8Array(n*(1<<n)*span);
  function reach(x,available,len){
   if(len===1+((a[x]>>y)&1))return true;
   if(len<2||len>2*(pop(available)+1)||!available)return false;
   const key=(available*n+x)*span+len, old=memo[key];if(old)return old>0;
   let m=available;
   while(m){
    const b=m&-m;m^=b;const z=31-Math.clz32(b);
    if(reach(z,available^b,len-1-((a[x]>>z)&1))){memo[key]=1;return true;}
   }
   memo[key]=-1;return false;
  }
  for(let x=0;x<y;x++)if(reach(x,full^(1<<x)^(1<<y),target)){conflicts[x]|=1<<y;conflicts[y]|=1<<x;}
 }
 let maximum=0;
 for(let m=1;m<=full;m++){
  const size=pop(m);if(size<=maximum)continue;
  let ok=true,s=m;
  while(s){const b=s&-s;s^=b;const x=31-Math.clz32(b);if(conflicts[x]&s){ok=false;break;}}
  if(ok)maximum=size;
 }
 return maximum;
}

const expected=[1,1,2,4,11,34,156,1044,6150,4487,1155,313,45,15,2,1];
const required=[0,0,0,0,0,0,6,7,6,3,4,0,0,0,0];
let catalogue=[[]];
const report=[];
for(let q=0;q<=15;q++){
 if(q===1)catalogue=[[0]];
 if(q>1)catalogue=extendByPaths(catalogue,16);
 if(catalogue.length!==expected[q])throw new Error("Unexpected catalogue order "+q);
 if(q===15){
  if(catalogue.some(w=>w.some(Boolean)))throw new Error("Noncomplete maximal core");
  continue;
 }
 let tested=0, remaining=0;
 for(const w of catalogue){
  const e=q*(q-1)/2-w.reduce((s,m)=>s+pop(m),0)/2;
  const target=(15-q)*43-105;
  const needs=[];
  for(let m=q;m<=15;m++)for(let a=0;a<=m-q;a++){
   const b=m-q-a,l=a+b,robust=q+b;
   const R=a*(3*m-q+1)-a*(a+1)/2+b*(2*m-q+12)-l*(l-1)/2;
   const raw=R-e-a*Math.max(0,robust-1),need=raw-target;
   if(need>0)needs.push({m,l,need});
  }
  if(!needs.length)continue;
  tested++;
  const alpha=alphaTarget(w,12);
  for(const {m,l,need} of needs){
   if(need<=l*(q-alpha))continue;
   if(m!==15||need>required[q])throw new Error("Uncovered omission requirement");
   remaining++;
  }
 }
 report.push({q,graphs:catalogue.length,tested,remaining});
}
return report;
