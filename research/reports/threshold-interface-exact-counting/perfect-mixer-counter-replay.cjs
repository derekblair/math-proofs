"use strict";
const assert=require("node:assert/strict");
const R=[2n,-2n,-1n,1n],W=[1n,-1n,2n,-2n];
const enc=b=>[b,1-b,b,1-b];
const sum=a=>a.reduce((s,x)=>s+x,0n);
const dot=(a,v)=>a.reduce((s,x,i)=>s+x*BigInt(v[i]),0n);
function model(n){
 const m=3*n+1,c=3*n, rows=[];
 const make=(terms,b)=>{
   const a=Array(m).fill(0n);for(const [j,w] of terms)a[j]+=BigInt(w);
   a[c]+=sum(a)-2n*BigInt(b)+1n;return a;
 };
 for(let i=0;i<n;i++)rows.push(make([[n+i,1],[2*n+i,1]],1));
 for(let i=0;i<n;i++)rows.push(make([...Array.from({length:i},(_,j)=>[j,1]),[i,-(i+1)]],i));
 for(let i=0;i<n;i++)rows.push(make([...Array.from({length:i},(_,j)=>[j,-1]),[i,i+1]],2));
 let cRow=Array(m).fill(0n);cRow[c]=1n;rows.push(cRow);
 const E=rows.flatMap(a=>W.map(w=>a.flatMap(z=>R.map(r=>w*z*r))));
 const B=E.reduce((b,r)=>{let s=sum(r.map(x=>x<0n?-x:x));return b>s?b:s;},0n);
 const K=(1n<<128n)*(B+1n),N=4*m,th=K*BigInt(N/2),M=E.map(r=>r.map(z=>z+K));
 assert(M.every(r=>sum(r)===K*BigInt(N)&&r.every(z=>z>0n)));
 for(let j=0;j<N;j++)assert.equal(sum(M.map(r=>r[j])),K*BigInt(N));
 return {m,c,N,rows,E,M,K,th};
}
const bits=(n,z)=>Array.from({length:n},(_,i)=>(z>>i)&1);
const num=x=>x.reduce((s,b,i)=>s+(b<<i),0);
const logicalStep=(n,rows,u)=>{
 const r=u.map(b=>2n*BigInt(b)-1n);
 return rows.map(row=>+(dot(row,r)>=0n));
};
let denseSteps=0,sparseSteps=0,logicalGateChecks=0,zeroCoords=0;
for(let n=1;n<=15;n++){
 const A=model(n),period=1<<(n+1);
 let u=[...Array(3*n).fill(0),1],initial=u.join(""),seen=new Set();
 for(let t=0;t<period;t++){
   let key=u.join("");assert(!seen.has(key));seen.add(key);
   assert.equal(num(u.slice(0,n)),(t>>1));
   let next=logicalStep(n,A.rows,u);logicalGateChecks+=A.m;
   if(n<=8){
     const v=u.flatMap(enc);
     const out=A.M.map(row=>{const z=dot(row,v);assert.notEqual(z,A.th);return +(z>=A.th);});
     assert.deepEqual(out,next.flatMap(enc));denseSteps++;
   } else sparseSteps++;
   u=next;
 }
 assert.equal(u.join(""),initial);assert.equal(seen.size,period);
 if(n<=6)for(let i=0;i<A.N;i++)for(let j=0;j<A.N;j++){
   assert.equal(sum(A.E[i].map((x,k)=>x*A.E[k][j])),0n);zeroCoords++;
 }
}
console.log(JSON.stringify({nMax:15,denseSteps,sparseSteps,logicalGateChecks,zeroCoords}));
