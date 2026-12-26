"use strict";
// Independent literal strip checker for the no-neighboring-holes pump.
const gcd=(a,b)=>b?gcd(b,a%b):a;
const lcm=(a,b)=>a/gcd(a,b)*b;
const sorted=a=>a.sort((a,b)=>a-b);

function verify(k,A) {
 const w=k+1,n=2*w, N=n+2*w;
 if(A.length!==w || A.some((a,i)=>!a&&!A[(i+1)%w])) throw Error("not in support");
 const E=Array.from({length:N},()=>[]);
 function e(v,u){E[v].push(u);E[u].push(v)}
 for(let i=0;i<w;i++){
  if(A[i])e(n+i,i===0?0:2*i-1);
  const a=A[i], x=A[(i+1)%w], s=+(a+x===1);
  if(x)e(2*i,i+1<w?2*i+2:n+w);
  if(a)e(2*i+1,i+k<w?2*(i+k)+1:n+w+1+i+k-w);
  if(s)e(2*i,2*i+1);
 }
 if(E.slice(0,n).some(row=>row.length!==2))throw Error("interior degree");
 const seen=new Set,p=Array(w).fill(-1);
 for(let i=0;i<w;i++){
  if(E[n+i].length!==A[i]||E[n+w+i].length!==A[i])throw Error("boundary support");
  if(!A[i])continue;
  let prev=-1,v=n+i;
  do{
   if(seen.has(v))throw Error("cycle/cap");
   seen.add(v);
   const u=E[v].find(x=>x!==prev);
   if(u===undefined)throw Error("lost rail");
   prev=v;v=u;
  }while(v<n);
  if(v<n+w||seen.has(v))throw Error("did not cross");
  p[i]=v-(n+w);seen.add(v);
 }
 if(seen.size!==n+2*A.filter(Boolean).length)throw Error("uncovered/cycle");
 const lengths=[], ids=new Set;
 for(let i=0;i<w;i++)if(A[i]&&!ids.has(i)){
  let u=i,count=0;
  do{if(ids.has(u))throw Error("not permutation");ids.add(u);u=p[u];count++;}while(u!==i);
  lengths.push(count);
 }
 let expected=[];
 if(A.every(Boolean))expected=[1,k];
 else {
  const start=A.indexOf(0);
  let run=0;
  for(let j=1;j<=w;j++){
   if(A[(start+j)%w])run++;
   else if(run){expected.push(run);run=0;}
  }
 }
 if(String(sorted(lengths))!==String(sorted(expected)))throw Error("wrong run cycle lengths");
 let order=1n;for(const len of lengths)order=lcm(order,BigInt(len));
 return {vertices:n,order};
}

function test(){
 let cases=0,interiorVertices=0,z=19700717;
 const random=()=>{z^=z<<13;z^=z>>>17;z^=z<<5;return z>>>0;};
 const count=(k,A)=>{cases++;interiorVertices+=verify(k,A).vertices};
 for(let k=2;k<=17;k++){
  const w=k+1;
  let common=1n;
  for(let m=0;m<(1<<w);m++){
   const A=Array.from({length:w},(_,i)=>m>>i&1);
   if(A.some((a,i)=>!a&&!A[(i+1)%w]))continue;
   const r=verify(k,A);cases++;interiorVertices+=r.vertices;common=lcm(common,r.order);
  }
  let expected=BigInt(k);for(let t=1;t<=k-2;t++)expected=lcm(expected,BigInt(t));
  if(common!==expected)throw Error("common period");
 }
 for(let k=18;k<=127;k++)for(let trial=0;trial<128;trial++){
  const w=k+1,A=new Array(w).fill(1);
  const rate=(trial%16)+1;
  for(let j=0;j<w;j++)if(A[(j+w-1)%w]&&A[(j+1)%w]&&(random()&15)<rate)A[j]=0;
  count(k,A);
 }
 console.log({cases,interiorVertices});
}
if (typeof module!=="undefined")module.exports={verify,test};
if (typeof require!=="undefined"&&require.main===module)test();
