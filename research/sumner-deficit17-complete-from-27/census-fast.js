// Exact inventory through four orders below stability for high-opposite-degree leaf parents.
function calculate(k,gap){
 const d=k-1-gap,n=d+k,M=k-2;
 if(3*(d-1)<=n-2||gap>6||gap<0)throw Error("Outside the no-three-centers range");
 function choose(x,m){
  let value=1n;for(let j=1;j<=m;j++)value=value*(x-BigInt(j-1))/BigInt(j);return value;
 }
 function coefficients(types,limit){
  let A=Array(limit+1).fill(0n);A[0]=1n;
  for(let b=1;b<types.length&&b<=limit;b++){
   const B=Array(limit+1).fill(0n);
   for(let t=0;t<=limit;t++)for(let c=0;t+c*b<=limit;c++)B[t+c*b]+=A[t]*choose(types[b]+BigInt(c)-1n,c);
   A=B;
  }
  return A;
 }
 const rooted=[0n,1n];
 for(let b=2;b<=M+1;b++)rooted[b]=coefficients(rooted.map(x=>2n*x),b-1)[b-1];
 const outward=coefficients(rooted,M),inward=coefficients([0n,...rooted.slice(2)],M);
 const raw=inward.reduce((a,v,e)=>a+v*outward[M-e],0n);
 let truncated=0n;
 function forest(excess,minB,files=[],q=0,ways=1n){
  if(!excess){
   if(q>d)truncated+=ways*outward[M-files.reduce((a,[b,c])=>a+(b-1)*c,0)];
   return;
  }
  for(let b=minB;b<=excess+1;b++)for(let c=1;(b-1)*c<=excess;c++)
   forest(excess-(b-1)*c,b+1,[...files,[b,c]],q+c,ways*choose(rooted[b]+BigInt(c)-1n,c));
 }
 for(let e=0;e<=M;e++)forest(e,2);
 const seen=new Map();
 const directed=(u,v,positive)=>positive?[u,v]:[v,u];
 function audit(edges){
  if(edges.length!==n-1)throw Error("Wrong edge count");
  const A=Array.from({length:n},()=>[]);
  for(const [u,v] of edges){A[u].push([v,1]);A[v].push([u,-1]);}
  function code(v,parent,sign){
   return "("+A[v].filter(([w])=>w!==parent).map(([w,s])=>(s*sign>0?"+":"-")+code(w,v,sign)).sort().join("")+")";
  }
  const words=new Set(), marks=new Set();
  let higher=false;
  for(const [v,J] of A.entries())if(J.length>=d+1)for(const sign of [-1,1]){
   const count=J.filter(([,s])=>s*sign<0).length;
   if(count<d||!J.some(([w,s])=>s*sign>0&&A[w].length===1))continue;
   marks.add(v);
   if(count>d)higher=true;
   else words.add(code(v,-1,sign));
  }
  if(!words.size)return;
  const key=[...marks].flatMap(v=>[code(v,-1,1),code(v,-1,-1)]).sort()[0];
  const record={words:[...words].sort(),higher};
  const previous=seen.get(key);
  if(previous&&JSON.stringify(previous)!==JSON.stringify(record))throw Error("Canonical disagreement");
  seen.set(key,record);
 }
 function fillLeaves(core,counts){
  const base=core.slice(), size=counts.length, start=size;
  const inp=counts.map((_,i)=>core.filter(([,y])=>y===i).length),degree=counts.map((_,i)=>core.filter(([x,y])=>x===i||y===i).length);
  function go(i,next){
   if(i===size){audit(base);return;}
   for(let inCount=0;inCount<=counts[i];inCount++){
    if(i<2){
     const outCount=counts[i]-inCount;
     const inward=inp[i]+inCount, outward=degree[i]-inp[i]+outCount;
     if(!(inward>=d&&outCount>=1)&&!(outward>=d&&inCount>=1))continue;
    }
    for(let j=0;j<counts[i];j++)base.push(directed(i,next+j,j>=inCount));
    go(i+1,next+counts[i]);base.length-=counts[i];
   }
  }
  go(0,start);
 }
 function orientSkeleton(skeleton,counts){
  for(let mask=0;mask<2**skeleton.length;mask++)fillLeaves(skeleton.map(([u,v],i)=>directed(u,v,(mask>>i)&1)),counts);
 }
 function prufer(size,cb){
  function words(left,W){
   if(left){
    for(let i=0;i<size;i++)words(left-1,[...W,i]);
    return;
   }
   const degrees=Array(size).fill(1), edges=[];
   for(const i of W)degrees[i]++;
   for(const i of W){
    const leaf=degrees.indexOf(1);
    edges.push([leaf,i]);degrees[leaf]--;degrees[i]--;
   }
   const [a,b]=degrees.flatMap((v,i)=>v===1?[i]:[]);
   edges.push([a,b]);cb(edges);
  }
  words(size-2,[]);
 }
 function partition(rem,min,run,cb){
  if(rem===0){cb(run);return;}
  for(let b=min;b<=rem;b++)partition(rem-b,b,[...run,b],cb);
 }
 for(let a=d+1;a<=n-(d+1);a++)for(let b=a;b<=n-a;b++){
  partition(n-a-b,1,[],others=>{
   const desired=[a,b,...others.map(x=>x+1)], known=new Set();
   prufer(desired.length,edges=>{
    const actual=Array(desired.length).fill(0);
    for(const [i,j] of edges){actual[i]++;actual[j]++;}
    const leaves=desired.map((v,i)=>v-actual[i]);
    if(leaves.some(v=>v<0))return;
    const A=desired.map(()=>[]);
    for(const [u,v] of edges){A[u].push(v);A[v].push(u);}
    function shape(v,p){return "("+desired[v]+":"+A[v].filter(u=>u!==p).map(u=>shape(u,v)).sort().join("")+")";}
    const key=A.map((_,i)=>shape(i,-1)).sort()[0];
    if(known.has(key))return;
    known.add(key);
    orientSkeleton(edges,leaves);
   });
  });
 }
 // One-center polarity ties and higher overlaps need degree at least 2d.
 // Choose each rooted underlying shape of an exceptional nonsingleton branch.
 const shapes=[[],[[]]];
 for(let h=2;h<=gap+1;h++){
  const canonical=new Map();
  prufer(h,edges=>{
   const A=Array.from({length:h},()=>[]);
   for(const [u,v] of edges){A[u].push(v);A[v].push(u);}
   function root(u,p){return "("+A[u].filter(v=>v!==p).map(v=>root(v,u)).sort().join("")+")";}
   const key=root(0,-1);
   if(!canonical.has(key))canonical.set(key,edges);
  });
  shapes[h]=[...canonical.values()];
  if(shapes[h].length!==[0,1,1,2,4,9,20,48][h])throw Error("Rooted unsigned small census");
 }
 for(let e=0;e<=gap;e++)partition(e,1,[],weights=>{
  function select(i,edges,offset){
   if(i===weights.length){
    for(let mask=0;mask<2**edges.length;mask++){
     const directedBranch=edges.map(([u,v],j)=>directed(u,v,(mask>>j)&1));
     for(let pos=0;pos<=n-offset;pos++){
      const all=directedBranch.slice();
      for(let w=offset;w<n;w++)all.push(directed(0,w,w-offset>=pos));
      audit(all);
     }
    }
    return;
   }
   const b=weights[i]+1;
   for(const shape of shapes[b]){
    select(i+1,[...edges,[0,offset],...shape.map(([u,v])=>[u+offset,v+offset])],offset+b);
   }
  }
  select(0,[],1);
 });
 let higher=0,duplicates=0;
 for(const record of seen.values()){
  if(record.higher)higher+=record.words.length;
  else duplicates+=record.words.length-1;
 }
 return {k,n,raw,slotCorrection:truncated,higher,duplicates,strict:raw-truncated-BigInt(higher+duplicates)};
}
const a=calculate(17,6),b=calculate(17,5);if(b.strict!==23724654663n)throw Error("Regression n28");console.log(JSON.stringify({a,b,total:a.strict+5536582331n},(_,x)=>typeof x==="bigint"?String(x):x));
