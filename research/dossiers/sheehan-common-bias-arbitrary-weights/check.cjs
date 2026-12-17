'use strict';
function family(root){
 const N=384,H=Array.from({length:N},()=>new Set()),edge=(u,v)=>{if(u===v||Math.min((u-v+N)%N,(v-u+N)%N)===1)throw Error('red overlap');H[u].add(v);H[v].add(u)};
 for(let block=0;block<4;block++){
  const start=96*block,target=block<2?0:1,B=[],A=[];
  for(let i=start;i<start+96;i++)(i%2===target?B:A).push(i);
  const b=B[8],w=[b-1,b+1],u=B.slice(0,16);for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)if((i^1)!==j)edge(u[i],u[j]);
  for(let t=0;t<2;t++){const xs=B.slice(16*(t+1),16*(t+2));for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)if(!((i<14&&j<14&&Math.min(j-i,14-j+i)===1)||(i===14&&j===15)))edge(xs[i],xs[j]);for(let i=0;i<14;i++)edge(w[t],xs[i]);}
  const a=A.filter(x=>!w.includes(x));for(let i=0;i<a.length;i++)for(let d=1;d<=7;d++)edge(a[i],a[(i+d)%a.length]);
 }
 if(H.some(x=>x.size!==14))throw Error('degree');
 const atoms=new Map(),parity=1-root%2;
 for(let i=0;i<N;i++){
  const D=[i,...H[i]];if(Math.floor(i/96)===Math.floor(root/96))continue;
  const z=D.filter(x=>x%2===parity).sort((a,b)=>a-b), Z=new Set(z), a=D.filter(x=>x%2!==parity);
  const g=a.map(v=>[(v+N-1)%N,(v+1)%N].filter(x=>!Z.has(x)));
  if(g.some(x=>!x.length))continue;
  const R=new Set();function grow(){
   const e=g.find(e=>!e.some(v=>R.has(v)));
   if(!e){if([...R].some(v=>!g.some(e=>e.filter(a=>R.has(a)).length===1&&e.includes(v))))return;
   const y=[...R].sort((a,b)=>a-b);atoms.set(z.join(',')+'|'+y.join(','),{z,y});return;}
   for(const v of e){R.add(v);grow();R.delete(v)}
  }grow();
 }
 return [...atoms.values()];
}

// Each dyadic weight below is a LOWER bound on every feasible positive weight.
function certify(root,lo=325n,hi=325n,den=1000n){
 const A=family(root), N=384,Q=1n<<52n,CAP=64n*Q;
 const odd=A.map(({z,y})=>{const nz=BigInt(z.length),ny=BigInt(y.length);const num=(den-hi)**nz*lo**ny;return [num,den**(nz+ny)-num]});
 let w=A.map(()=>0n),limit=70;
 for(let t=1;t<=limit;t++){
  const Z=Array(N).fill(0n),Y=Array(N).fill(0n);
  A.forEach(({z,y},i)=>{for(const v of z)Z[v]+=w[i];for(const v of y)Y[v]+=w[i]});
  w=A.map(({z,y},i)=>{
   const [n,d]=odd[i];let l=n*Q/d;
   for(const [list,sums] of [[z,Y],[y,Z]])for(const p of list){l=l*(Q+sums[p])/Q;if(l>=CAP)return CAP}
   return l;
  });
  const max=w.reduce((max,x,i)=>x>w[max]?i:max,0);
  if(w[max]<Q/50n)continue;
  const a=A[max],az=new Set(a.z),ay=new Set(a.y),[nu,de]=odd[max];
  for(let i=0;i<A.length;i++){
   if(i===max)continue;
   const b=A[i],s=BigInt(b.z.filter(v=>ay.has(v)).length+b.y.filter(v=>az.has(v)).length);
   if(s<2n)continue;
   const [nv,dv]=odd[i],pow=s*s-1n;
   if(nu*nv**s*w[max]**pow>de*dv**s*Q**pow)
    return {root,size:A.length,round:t,atom:a,opposite:b,conflicts:Number(s),weightNumerator:String(w[max]),weightDenominator:String(Q)};
  }
 }
 return null;
}

const report=Array.from({length:4},(_,i)=>[96*i,96*i+1]).flat().map(r=>certify(r,3249n,3251n,10000n));
if(report.some(x=>x===null))throw Error('unresolved root type');
console.log(JSON.stringify(report));
