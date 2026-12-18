// Independent cross-check, using literal path words, size partitions and binomial weights.
const RO=[0,1,2,7,26,107,458,2058,9498,44947,216598,1059952,5251806];
const expected=[65488,0,32360,22230,63990,110550,186745,326076,582800,260718,510224,327228];
function chooseMultiset(n,m) {
 if(n===0)return m===0?1:0;
 let r=1;
 for(let k=1;k<=m;k++){
  r=r*(n+k-1)/k;
  if(!Number.isSafeInteger(r))throw Error("Nonexact binomial");
 }
 return r;
}
function rootedPaths(b){
 const regular=new Set(), exceptions=new Set();
 for(let k=0;k<2**(b-1);k++){
  const s=Array.from({length:b-1},(_,i)=>(k>>i)&1);
  const reflected=s.slice().reverse().map(v=>1-v).join("");
  const w=s.join("");
  const exceptional=[3,5,7].includes(b)&&s.every((v,i)=>i===0||v!==s[i-1]);
  for(let r=0;r<b;r++){
   const a=r+":"+w, c=(b-1-r)+":"+reflected;
   (exceptional?exceptions:regular).add(a<c?a:c);
  }
 }
 return [regular.size,exceptions.size];
}
function side(spend, inward) {
 let ways=0;
 const jobs=[];
 function types(partition,at,count){
  if(at===partition.length){
   if(inward&&spend===11&&jobs.length===2)return;
   const left=jobs.reduce((n,[b])=>n+b,inward?12-jobs.length:1);
   let remaining=left;
   for(const [b,delta] of jobs.slice().sort((a,b)=>b[1]-a[1])){
    remaining-=b;
    if(remaining<delta)return;
   }
   ways+=count;
   return;
  }
  const [b,m]=partition[at], [p,t]=P[b];
  const weights=[[inward?0:p,0],[t,1],[RO[b]-p-t,Math.ceil((11*b-23)/7)]];
  for(let i=0;i<=m;i++)for(let j=0;i+j<=m;j++){
   const reps=[i,j,m-i-j];
   let v=count;
   for(let k=0;k<3;k++)v*=chooseMultiset(weights[k][0],reps[k]);
   if(!v)continue;
   for(let k=0;k<3;k++)for(let r=0;r<reps[k];r++)jobs.push([b,weights[k][1]]);
   types(partition,at+1,v);
   jobs.length-=m;
  }
 }
 function partition(rem,min,groups){
  if(rem===0){types(groups,0,1);return;}
  for(let w=min;w<=rem;w++)for(let m=1;m*w<=rem;m++)partition(rem-w*m,w+1,[...groups,[w+Number(inward),m]]);
 }
 partition(spend,inward?2:1,[]);
 return ways;
}
const P=RO.map((_,b)=>b?rootedPaths(b):[0,0]);
const rows=expected.map((_,m)=>side(m,true)*side(11-m,false));
if(rows.toString()!==expected.toString())throw Error("Partition count mismatch");
console.log("Verified all 12 disjoint weights and the total "+rows.reduce((a,b)=>a+b,0));