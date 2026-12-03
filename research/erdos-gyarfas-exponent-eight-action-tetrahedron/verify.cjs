'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict');
function add(a,b){let n=0;for(let k=0;k<3;k++){const q=((a>>(2*k))+(b>>(2*k)))&3;n+=q<<(2*k);}return n;}
const E=[[0,1,0],[0,2,0],[0,3,0],[1,2,1],[1,3,4],[2,3,16]],H={
 K4:E.map(x=>x.slice(0,2)),tetraSub:[[0,4],[4,1],[0,2],[0,3],[1,2],[1,3],[2,3]],
 cube:[[0,1],[1,2],[2,3],[3,0],[4,5],[5,6],[6,7],[7,4],[0,4],[1,5],[2,6],[3,7]],
 prism:[[0,1],[1,2],[2,0],[3,4],[4,5],[5,3],[0,3],[1,4],[2,5]]};
const bit=a=>1n<<BigInt(a),power=a=>a>=4&&!(a&(a-1));
function elements(h){return Array.from({length:64},(_,i)=>i).filter(x=>h&bit(x));}
function subgroups(){const Q=[1n],S=new Set(Q);for(let k=0;k<Q.length;k++){
 const h=Q[k],A=elements(h);for(let x=1;x<64;x++)if(!(h&bit(x))){let v=h,z=x;for(let i=1;i<4;i++,z=add(z,x))for(const y of A)v|=bit(add(y,z));if(!S.has(v)){S.add(v);Q.push(v);}}
 }return Q;}
function build(h){const I=elements(h),id=Array(64).fill(-1),reps=[];for(let i=0;i<64;i++)if(id[i]===-1){const t=reps.length;reps.push(i);for(const u of I)id[add(i,u)]=t;}
 if(reps.length<=4||reps.every(i=>id[add(i,i)]===0))return null;
 const n=4*reps.length,A=new Map();for(let s=0;s<reps.length;s++)for(let j=0;j<E.length;j++){const [a,b,g]=E[j],x=4*s+a,y=4*id[add(reps[s],g)]+b,k=j<3?0:j-2;A.set(x*n+y,k);A.set(y*n+x,-k);}
 return {n,A};}
function checkUniform({n,A},w){
 const {N,ell,branch,interior}=w;assert([1,2,4,8].includes(ell));const E=H[N];assert(E);assert.equal(interior.length,E.length);
 assert.equal(branch.length,1+Math.max(...E.flat()));assert(interior.every(p=>p.length===ell-1));const all=[...branch,...interior.flat()];assert(all.every(x=>Number.isInteger(x)&&x>=0&&x<n));assert.equal(new Set(all).size,all.length);
 for(let i=0;i<E.length;i++){const [a,b]=E[i],P=[branch[a],...interior[i],branch[b]];for(let j=1;j<P.length;j++)assert(A.has(P[j-1]*n+P[j]));}
}
function checkBar({n,A},w){
 const {x,y,P}=w;assert(power(x.length)&&power(y.length)&&power(x.length+y.length+2*(P.length-1)));
 const all=[...x,...y,...P.slice(1,-1)];assert(all.every(v=>Number.isInteger(v)&&v>=0&&v<n));assert.equal(new Set(all).size,all.length);assert(x.includes(P[0])&&y.includes(P.at(-1)));
 for(let j=1;j<P.length;j++)assert(A.has(P[j-1]*n+P[j]));
 function exp(w){const a=[0,0,0];for(let i=0;i<w.length;i++){const k=A.get(w[i]*n+w[(i+1)%w.length]);assert(k!==undefined);if(k)a[Math.abs(k)-1]+=Math.sign(k);}return a;}
 const a=exp(x),b=exp(y);for(let i=0;i<3;i++)for(let j=0;j<i;j++)assert(a[i]*b[j]===a[j]*b[i]);
}
const input=JSON.parse(fs.readFileSync(process.argv[2],'utf8')),C=new Map();
for(const x of input){assert(!C.has(x.kernel));C.set(x.kernel,x);}
const seen=new Set(),count={};let uniform=0,bars=0;
for(const h of subgroups()){
 const Q=build(h);if(!Q)continue;
 const r=C.get(String(h));assert(r);assert(!seen.has(r.kernel));seen.add(r.kernel);
 const n=Q.n/4;count[n]=(count[n]??0)+1;
 if(r.kind==='uniform'){checkUniform(Q,r.w);uniform++;}else{assert.equal(r.kind,'bar');checkBar(Q,r.w);bars++;}
}
assert.equal(seen.size,C.size);
console.log(JSON.stringify({profiles:seen.size,uniform,bars,byQuotientOrder:count}));
