"use strict";

function cycleIndicator(a,b){
 let v=0;
 for(let i=0;i<a.length/2;i++){
  v=b[a[v]];
  if(v===0)return 2*(i+1)===a.length;
 }
 return false;
}

function pairPatch(a,edges){
 const b=a.slice();
 for(const [u,v] of edges){b[u]=v;b[v]=u;}
 return b;
}

function* allMatchings(remaining,partner){
 if(remaining.length===0){yield partner.slice();return;}
 const a=remaining[0];
 for(let i=1;i<remaining.length;i++){
  const b=remaining[i];
  partner[a]=b;partner[b]=a;
  yield* allMatchings(remaining.slice(1,i).concat(remaining.slice(i+1)),partner);
 }
}

function explicitBasis(t){
 if(t===2)return [[1,0]];
 const ans=[];
 for(const a of explicitBasis(t-2)){
  const x=a[t-3];
  ans.push(pairPatch(a.concat(-1,-1),[[x,t-2],[t-3,t-1]]));
  ans.push(a.concat(t-1,t-2));
 }
 return ans;
}

const memo=new Map;
function appendBit(bits,last){
 let out=0n, i=last;
 for(let w=bits;w;w>>=1n,i+=2)if(w&1n)out|=1n<<BigInt(i);
 return out;
}

function coordinates(M){
 const t=M.length;
 if(t===2)return 1n;
 const key=String.fromCharCode(...M);
 const prior=memo.get(key);
 if(prior!==undefined)return prior;
 const a=t-3,b=t-2,c=t-1;
 function peelBc(N){return appendBit(coordinates(N.slice(0,t-2)),1);}
 function peelAc(N){
  const W=N.slice(0,a).concat(N[b]);
  W[N[b]]=a;
  return appendBit(coordinates(W),0);
 }
 function expandAb(N){
  const z=N[c];
  return peelBc(pairPatch(N,[[b,c],[a,z]])) ^ peelAc(pairPatch(N,[[a,c],[b,z]]));
 }
 let result;
 if(M[b]===c)result=peelBc(M);
 else if(M[a]===c)result=peelAc(M);
 else if(M[a]===b)result=expandAb(M);
 else {
  const x=M[a],y=M[b],z=M[c];
  const first=pairPatch(M,[[a,b],[c,y],[x,z]]);
  const second=pairPatch(M,[[a,c],[b,z],[x,y]]);
  result=expandAb(first)^peelAc(second);
 }
 memo.set(key,result);
 return result;
}

function audit(){
 const four=[[1,0,3,2],[2,3,0,1],[3,2,1,0]];
 for(const e of four)if(four.filter(q=>cycleIndicator(q,e)).length!==2)throw Error("four-port relation");
 const six=[[3,4,5,0,1,2],[1,0,4,5,2,3],[2,5,0,4,3,1]];
 const S=[...allMatchings([0,1,2,3,4,5],[])];
 const masks=six.map(m=>S.map(e=>Number(cycleIndicator(m,e))).join(""));
 for(const e of S)if(cycleIndicator(six[0],e)!==(cycleIndicator(six[1],e)!==cycleIndicator(six[2],e)))throw Error("six-port relation");
 let basisTests=0,coordinateTests=0,matchings=0;
 for(let t=2;t<=12;t+=2){
  const B=explicitBasis(t);
  for(let i=0;i<B.length;i++)for(let j=0;j<B.length;j++){
   if(cycleIndicator(B[i],B[j])!==(i+j===B.length-1))throw Error("basis complement");
   basisTests++;
  }
  for(const M of allMatchings(Array.from({length:t},(_,i)=>i),[])){
   const c=coordinates(M);
   for(let j=0;j<B.length;j++){
    const bit=Boolean((c>>BigInt(B.length-1-j))&1n);
    if(bit!==cycleIndicator(M,B[j]))throw Error("coordinate mismatch");
    coordinateTests++;
   }
   matchings++;
  }
 }
 return {four:4-1,six:S.length,masks,basisTests,coordinateTests,matchings};
}

if(typeof module!=="undefined")module.exports={audit,coordinates,explicitBasis,cycleIndicator};
function auditRandomPairs(){
 let seed=2773147, checked=0;
 function rand(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;}
 function matching(n){
  const v=Array.from({length:n},(_,i)=>i), m=Array(n);
  for(let i=n-1;i>0;i--){const j=rand(i+1);[v[i],v[j]]=[v[j],v[i]];}
  for(let i=0;i<n;i+=2){m[v[i]]=v[i+1];m[v[i+1]]=v[i];}
  return m;
 }
 for(const n of [14,16,18,20]){
  const t=1<<(n/2-1);
  for(let i=0;i<256;i++){
   const A=matching(n),B=matching(n);
   let x=coordinates(A),y=coordinates(B),p=0,rev=0n;
   for(let j=0;j<t;j++,y>>=1n)rev=(rev<<1n)|(y&1n);
   for(x&=rev;x;x&=x-1n)p^=1;
   if(Boolean(p)!==cycleIndicator(A,B))throw Error("random factorization mismatch");
   checked++;
  }
 }
 return checked;
}

function checkJumpNinePayload(data){
 const id=g=>g.left*1024+g.right;
 const old=new Map(data.old.map(g=>[id(g),g]));
 const selected=[...data.final,...data.mirrors,...data.remaining];
 const done=new Set;
 let words=0;
 if(old.size!==9353||selected.length!==9353)throw Error("unexpected row count");
 for(const g of selected){
  const key=id(g), target=old.get(key);
  if(!target||done.has(key)||!g.words.length)throw Error("duplicate or empty row");
  done.add(key);
  const active=target.M.map((x,i)=>x>=0?i:-1).filter(i=>i>=0);
  const index=new Map(active.map((i,j)=>[i,j]));
  const restrict=M=>active.map(i=>index.get(M[i]));
  let sum=0n;
  for(const item of g.words){
   if(item.M.some((x,i)=>(x>=0)!==(target.M[i]>=0)))throw Error("different support");
   sum^=coordinates(restrict(item.M));words++;
  }
  if(sum!==coordinates(restrict(target.M)))throw Error("elementary row identity failed");
 }
 return {certificates:done.size,words};
}

if(typeof module!=="undefined"&&require.main===module){
 console.log(audit(),{randomPairs:auditRandomPairs()});
 if(process.argv[2]){
  const raw=JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8"));
  console.log(checkJumpNinePayload(raw));
 }
}
