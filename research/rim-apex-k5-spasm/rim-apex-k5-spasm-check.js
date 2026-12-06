const bits=x=>x.toString(2).replaceAll("0","").length;
const base=[[8,4,false,70,6564],[9,4,false,126,19680],[9,3,true,84,262140],[10,3,true,120,1048580]];
const X=Array.from({length:5},()=>Array(5).fill(0));let id=0;
for(let x=0;x<5;x++)for(let y=0;y<x;y++)X[x][y]=X[y][x]=1<<id++;
const all=(1<<10)-1,star=X[0].reduce((a,b)=>a|b,0);
const binary=n=>Array.from({length:1<<n},(_,i)=>i);
function popWitness(r,k,allowZero){
 const hit=new Map();let walks=0;
 function rec(v,mask){
  if(v.length===r){
   if(v[0]===v.at(-1))return;
   walks++;mask|=X[v[0]][v.at(-1)];
   if((mask|star)!==all)return;
   let valid=0;for(let i=0;i<r;i++)if(v[i])valid|=1<<i;
   for(let m=valid;m;m=(m-1)&valid){
    if(bits(m)!==k||hit.has(m))continue;
    let q=mask;for(let j=0;j<r;j++)if(m>>j&1)q|=X[0][v[j]];
    if(q===all)hit.set(m,v.slice());
   }
   return;
  }
  for(let hue=allowZero?0:1;hue<5;hue++)if(hue!==v.at(-1))rec(v.concat(hue),mask|(v.length?X[hue][v.at(-1)]:0));
 }
 rec([],0);return {hit,walks};
}
function rgsWitness(r,k,allowZero,spoke){
 // Generate labeled set partitions one pattern at a time, with apex as the first,
 // fixed node. No rim-prefix edge-mask pruning; check every completed partition.
 function rec(v,max){
  if(v.length===r+1){
   if(max!==4)return null;
   const simple=new Set();
   const add=(p,q)=>{if(v[p]===v[q])return false;simple.add([v[p],v[q]].sort().join());return true;};
   for(let i=0;i<r;i++){
    if(!add(1+i,1+(i+1)%r))return null;
    if(spoke>>i&1&&!add(0,1+i))return null;
   }
   return simple.size===10?v.slice(1):null;
  }
  const i=v.length-1;
  for(let j=(!allowZero||spoke>>i&1)?1:0;j<=Math.min(max+1,4);j++){
   const ans=rec(v.concat(j),Math.max(max,j));if(ans)return ans;
  }
  return null;
 }
 return rec([0],0);
}
function validate(r,m,v,requireNonzero=false){
 if(!v||v.length!==r||v.some((q,i)=>q===v[(i+1)%r]||!q&&(requireNonzero||m>>i&1)))return false;
 const got=new Set(v.map((q,i)=>[q,v[(i+1)%r]].sort().join()));
 for(let i=0;i<r;i++)if(m>>i&1)got.add("0,"+v[i]);
 return got.size===10;
}
const rec={} , tables={};
for(const [r,k,allowZero,count,expectedWalks] of base){
 const {hit,walks}=popWitness(r,k,allowZero), key=r+"/"+k;
 if(walks!==expectedWalks||hit.size!==count)throw Error({key,walks,n:hit.size});
 let used=0;
 for(const m of binary(r).filter(m=>bits(m)===k)){
  if(!validate(r,m,hit.get(m),!allowZero)||!validate(r,m,rgsWitness(r,k,allowZero,m),!allowZero))throw Error([r,k,m]);
  used++;
 }
 rec[key]=[walks,used];tables[key]=Object.fromEntries(hit);
}
for(let r=3;r<=8;r++)for(let k=3;k<=r;k++){
 const got=popWitness(r,k,true).hit.size;
 if(got!==(r===8&&k>=4?binary(r).filter(m=>bits(m)===k).length:0))throw Error([r,k,got]);
}
console.log({rec,baseWitnessCount:Object.values(tables).reduce((a,x)=>a+Object.keys(x).length,0)});
