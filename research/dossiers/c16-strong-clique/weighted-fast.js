
function extendByPaths(bank,target){
 const next=new Map();
 for(const a of bank){
  const n=a.length, full=(1<<n)-1;
  let masks=Array.from({length:1<<n},(_,k)=>k);
  if(2*(n+1)>=target){
   for(let end=1;end<n&&masks.length;end++){
    const memo=new Int8Array(n*(1<<n)*(target-1));
    function reachable(x,available,length){
     if(length===1+((a[x]>>end)&1))return true;
     if(length<2||length>2*(pop(available)+1)||available===0)return false;
     const key=(available*n+x)*(target-1)+length;
     const old=memo[key];
     if(old)return old>0;
     let m=available;
     while(m){
      const b=m&-m;m^=b;const z=31-Math.clz32(b);
      if(reachable(z,available^b,length-1-((a[x]>>z)&1))){memo[key]=1;return true;}
     }
     memo[key]=-1;return false;
    }
    for(let start=0;start<end&&masks.length;start++){
     let kinds=0;
     for(const m of masks){
      kinds|=1<<(((m>>start)&1)+((m>>end)&1));
      if(kinds===7)break;
     }
     let excluded=0;
     for(let k=0;k<=2;k++)if(kinds&(1<<k)){
      if(reachable(start,full^(1<<start)^(1<<end),target-2-k))excluded|=1<<k;
     }
     if(excluded)masks=masks.filter(m=>!(excluded&(1<<(((m>>start)&1)+((m>>end)&1)))));
    }
   }
  }
  for(const m of masks){
   const b=a.map((row,i)=>row|(((m>>i)&1)<<n));b.push(m);
   insert(next,b);
  }
 }
 return [...next.values()].flat().map(x=>x.a);
}
