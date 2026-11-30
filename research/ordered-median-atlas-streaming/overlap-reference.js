
"use strict";
function pop(n){n=n-((n>>>1)&0x55555555);n=(n&0x33333333)+((n>>>2)&0x33333333);return (((n+(n>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function slots(h){
 const E=[];
 for(let j=2;j<h;j++)for(let i=0;i<j-1;i++)E.push([i,j]);
 return E;
}
function bitIndex(i,j){return (j-1)*(j-2)/2+i;}
function dropFirst(h,word){
 let result=0;
 for(const [i,j] of slots(h))if(i>0&&(word>>>bitIndex(i,j)&1))result|=1<<bitIndex(i-1,j-1);
 return result;
}
function inMasks(h,word,exclude=false){
 const X=new Uint16Array(h);
 for(let j=1;j<h;j++)for(let i=0;i<j;i++){
  if(exclude&&i===0&&j===h-1)continue;
  if(j-i>1&&(word>>>bitIndex(i,j)&1))X[i]|=1<<j;else X[j]|=1<<i;
 }
 return X;
}
function directDP(h,word){
 const incoming=inMasks(h,word), r=new Uint8Array(1<<h);
 for(let S=1;S<r.length;S++){
  let best=0;
  for(let ss=S;ss;ss&=ss-1){
   const low=ss&-ss,v=31-Math.clz32(low),rest=S^low;
   best=Math.max(best,r[rest]+pop(incoming[v]&rest));
  }
  r[S]=best;
 }
 return r;
}
function join(h,records,keepDP=true,verify="none"){
 const prefixMask=(1<<slots(h-2).length)-1;
 const bySuffix=new Map();
 for(const r of records){
  const k=dropFirst(h-1,r.word);
  if(!bySuffix.has(k))bySuffix.set(k,[]);
  bySuffix.get(k).push(r);
 }
 const head=1, tail=1<<(h-1), both=head|tail, E=1<<bitIndex(0,h-1);
 const A=new Uint8Array(1<<(h-2)), B=new Uint8Array(A.length);
 const result=[];
 let candidates=0, invalid=0, forwardOnly=0, bothValid=0, directChecked=0;
 const idTotal=h*(h-1)/2;
 for(const suffix of records){
  const k=suffix.word&prefixMask, prefixes=bySuffix.get(k);
  if(!prefixes)continue;
  const newEdges=suffix.word>>>slots(h-2).length<< (bitIndex(0,h-1)+1);
  for(const prefix of prefixes){
   candidates++;
   const word=prefix.word|newEdges, inbound=inMasks(h,word,true);
   for(let S=0;S<A.length;S++){
    const middle=S<<1, M=middle|both;
    let af=prefix.dp[middle|head]+pop(inbound[h-1]&middle);
    let ab=suffix.dp[(middle|tail)>>>1]+pop(inbound[0]&middle);
    for(let m=S;m;m&=m-1){
     const x=m&-m, v=32-Math.clz32(x);
     const g=pop(inbound[v]&(M^(x<<1)));
     af=Math.max(af,g+A[S^x]);
     ab=Math.max(ab,g+B[S^x]);
    }
    A[S]=af;B[S]=ab;
   }
   const id=idTotal-pop(word)-1;
   const admissible=[A.at(-1)<=id&&B.at(-1)<=id+1,A.at(-1)<=id&&B.at(-1)+1<=id];
   if(admissible[0]&&!admissible[1])forwardOnly++;
   else if(admissible[1])bothValid++;
   else invalid++;
   for(let backward=0;backward<2;backward++){
    const w=word|(backward?E:0);
    if(verify==="all"||(verify==="sample"&&(w%1021===0||w===0))){
     const direct=directDP(h,w);
     if((direct.at(-1)===idTotal-pop(w))!==admissible[backward])throw Error('literal verdict differs');
     if(admissible[backward]&&keepDP){
      for(const [S,val] of direct.entries()){
       const d=(S&both)===both?Math.max(A[S>>>1&(A.length-1)]+1-backward,B[S>>>1&(A.length-1)]+backward):(S&1)?prefix.dp[S]:suffix.dp[S>>>1];
       // For subsets lacking both endpoints, one of the two proper intervals contains the subset.
       if((S&both)===both&&d!==val)throw Error('cached two-boundary optimum differs');
      }
     }
     directChecked++;
    }
    if(!admissible[backward])continue;
    let dp=null;
    if(keepDP){
     dp=new Uint8Array(1<<h);
     for(let S=0;S<dp.length;S++){
      if((S&both)===both){
       const j=S>>>1&(A.length-1);
       dp[S]=Math.max(A[j]+1-backward,B[j]+backward);
      }else dp[S]=(S&tail)?suffix.dp[S>>>1]:prefix.dp[S];
     }
    }
    result.push({word:w,dp});
   }
  }
 }
 if(result.length!==forwardOnly+2*bothValid||new Set(result.map(x=>x.word)).size!==result.length)
  throw Error('join accounting or duplicate words');
 return {result,candidates,invalid,forwardOnly,bothValid,directChecked};
}


const limit=Number(process.argv[2]||"8");
let prev=[{word:0,dp:directDP(2,0)}];
for(let h=3;h<=limit;h++)prev=join(h,prev,h<limit).result;
const words=prev.map(x=>x.word).sort((a,b)=>a-b);
for(let i=0;i<words.length;i+=1024)process.stdout.write(words.slice(i,i+1024).join("\n")+"\n");
