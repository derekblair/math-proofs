import assert from 'node:assert/strict';
const F={p:[0,1,0],a:0,b:1};
const G={p:[0,1,3,7,47,0,32,1|32|64],a:0,b:4};
// A0<...<A4, B0<B1<B2, A0<B2, B0<A4.
const C={p:[0,0,0,1,2,15],a:1,b:4};
function list(p){
  const ret=[];
  const go=(m,w)=>{if(w.length===p.length)ret.push(w);else for(let i=0;i<p.length;i++)if(!(m>>i&1)&&(m&p[i])===p[i])go(m|1<<i,[...w,i]);};go(0,[]);return ret;
}
function flags({p,a,b}){
  const d=[[0,0],[0,0]];
  for(const w of list(p))d[+(w[0]===a)][+(w.at(-1)===b)]++;
  return d;
}
assert.deepEqual(flags(F),[[0,1],[1,1]]);
assert.deepEqual(flags(G),[[6,14],[14,20]]);
const make=({p,a,b})=>flags({p,a,b}).map(([u,v])=>[u+v,u+2*v].map(BigInt));
const mf=make(F),mg=make(G);
assert.deepEqual(mf,[[1n,2n],[2n,3n]]);
assert.deepEqual(mg,[[20n,34n],[34n,54n]]);
const mul=(M,[a,b])=>M.map(r=>r[0]*a+r[1]*b);
const tail=(M,n)=>{const r=[[0n,1n]];while(r.length<=n)r.push(mul(M,r.at(-1)));return r;};
const ft=tail(mf,1000),gt=tail(mg,2000);
const totals=([a,b],[c,d])=>[42n*b*d+15n*a*d+12n*b*c+3n*a*c,27n*b*d+7n*a*d+12n*b*c+3n*a*c];
function literal(ms,ns){
 const blocks=[...Array(ms).fill(F),C,...Array(ns).fill(G)];
 const p=[];let o=0,mark=-1,ci;
 for(const bl of blocks){
   if(bl===C)ci=o;
   const preceding=(1n<<BigInt(o))-1n;
   for(let j=0;j<bl.p.length;j++){
     let anc=preceding|(BigInt(bl.p[j])<<BigInt(o));
     if(j===bl.a&&mark>=0)anc^=1n<<BigInt(mark);
     p.push(anc);
   }
   mark=o+bl.b;o+=bl.p.length;
 }
 const degree=Array(o).fill(0);
 for(let j=0;j<o;j++)for(let i=0;i<j;i++){
   if(p[j]>>BigInt(i)&1n)assert.equal(p[i]&p[j],p[i]);
   else {degree[i]++;degree[j]++;}
 }
 assert(Math.max(...degree)<=5);
 let q=new Map([[0n,[1n,0n]]]);
 for(let t=0;t<o;t++){
   let nq=new Map();
   for(const [m,[z,g]] of q)for(let i=0;i<o;i++){
     const b=1n<<BigInt(i);if((m&b)||(m&p[i])!==p[i])continue;
     const u=m|b, old=nq.get(u)??[0n,0n];old[0]+=z;
     old[1]+=i===ci+4&&(m>>BigInt(ci+3)&1n)?z:g;nq.set(u,old);
   }
   q=nq;
 }
 return q.get((1n<<BigInt(o))-1n);
}
let cert=0,plus=0,minus=0,zero=0,running=0;
for(let m=0;m<=5;m++)for(let n=0;n<=5;n++){
 assert.deepEqual(literal(m,n),totals(ft[m],gt[n]));cert++;
}
const Q=([a,b])=>a*a+a*b-b*b;
for(let n=0;n<1000;n++){
 assert.equal(Q(ft[n+1]),-Q(ft[n]));
 assert.equal(Q(gt[n+1]),-76n*Q(gt[n]));
}
for(let m=0;m<=150;m++)for(let n=0;n<=150;n++){
 const [Z,N]=totals(ft[m],gt[n]), s=3n*N-2n*Z;assert(3n*N>Z);
 if(s>0n)plus++;else if(s<0n)minus++;else zero++;
}
// Slope from stable nonunit expressions (illustration only).
const R=Math.abs((2-Math.sqrt(5))/(2+Math.sqrt(5)));
const S=(17*Math.sqrt(5)-37)/(37+17*Math.sqrt(5));
const slope=Math.log(R)/Math.log(S);
for(let m=2;m<=1000;m+=2){
 let lo=0,hi=1000;
 while(lo<hi){const a=Math.ceil((lo+hi)/2);const [z,n]=totals(ft[m],gt[2*a]);if(3n*n<=2n*z)lo=a;else hi=a-1;}
 const b=2*lo;
 assert(Math.abs(b-slope*m)<5);
 for(let n=Math.max(0,b-8);n<=b+8;n+=2){const [Z,N]=totals(ft[m],gt[n]);assert.equal(3n*N<=2n*Z,n<=b);running++;}
}
console.log({cert,plus,minus,zero,slope,running});


const mm=([a,b],[c,d])=>[a*c+5n*b*d,a*d+b*c];
const algsign=([a,b])=>{
 if(a===0n)return b>0n?1:b<0n?-1:0;
 if(b===0n||(a>0n)===(b>0n))return a>0n?1:-1;
 const D=a*a-5n*b*b;return (D>0n?1:D<0n?-1:0)*(a>0n?1:-1);
};
const qfp=[[1n,0n]], qgp=[[1n,0n]], ds=[1n];
for(let j=1;j<=150;j++){
 qfp.push(mm(qfp.at(-1),[-9n,4n]));
 qgp.push(mm(qgp.at(-1),[-1407n,629n]));
 ds.push(38n*ds.at(-1));
}
let exactLogSigns=0;
for(let m=0;m<=150;m++)for(let n=0;n<=150;n++){
 const [Z,N]=totals(ft[m],gt[n]);
 const L=mm([7n,1n],qgp[n]),R=mm([7n,-1n],qfp[m]);
 const s=algsign([L[0]-ds[n]*R[0],L[1]-ds[n]*R[1]]);
 const t=3n*N-2n*Z;
 assert(s!==0);
 assert.equal(s,t<0n?1:t>0n?-1:0);
 exactLogSigns++;
}
console.log({exactLogSigns});

for(const [block,ij] of [[G,[2,6]],[C,[0,1]]])for(const x of [0,1])for(const y of [0,1]){
 let N=0,Z=0;
 for(const w of list(block.p)){
  const weight=(1+x*(w[0]===block.a))*(1+y*(w.at(-1)===block.b));
  Z+=weight;N+=weight*(w.indexOf(ij[0])<w.indexOf(ij[1]));
 }
 assert(3*N>=Z&&3*N<=2*Z);
}
