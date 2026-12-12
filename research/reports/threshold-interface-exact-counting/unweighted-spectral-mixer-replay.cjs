// Exact integral replay: no external dependencies.
const assert=(p,m)=>{if(!p)throw Error(m)};
const U=(v,k)=>1-2*((v>>k)&1), R=(v,p)=>p?-U(v,0)*U(v,1)*U(v,2):U(v,0)*U(v,1);
const parity=x=>{let p=0;while(x){p^=1;x&=x-1;}return p};
const enc=s=>Uint8Array.from({length:24},(_,v)=>Number(s*U(v,0)+U(v,1)+U(v,2)>0));
const codePlus=enc(1),codeMinus=enc(-1),same=(a,b)=>a.every((v,i)=>v===b[i]);
const raw=(v,pad)=>Uint8Array.from({length:24},(_,j)=>j===0?v:j<8?Number(pad):j<16?1:0);
function build(n,gates){
 const I=2*n,A=3*n,G=A+2,F=G+gates.length,B=F+(F&1);
 let M=1;while(M<5*B+2)M*=2;const N=24*M;
 function mode(i,j,k){
  if(j>=B)return parity(i&j);
  if(i>=B)return 0;
  if(j<I)return k===0&&i>=I&&i<A&&j!==i-I?1:0;
  if(k!==0)return j===A||j===A+1?2:0;
  if(i<I||i===A||i===A+1||i>=F)return j===A?2:0;
  if(i<A)return 0;
  const g=gates[i-G];
  if(j===A&&g.bias!==0)return g.bias>0?2:3;
  const w=g.parents.find(p=>p[0]===j);
  return w?(w[1]>0?2:3):0;
 }
 const modes=Array.from({length:M},(_,i)=>Uint8Array.from({length:3*B},(_,q)=>mode(i,Math.floor(q/3),q%3)));
 // Independent literal signed matrix entry.
 function e(i,j){const k=Math.floor((j%24)/8),m=mode(Math.floor(i/24),Math.floor(j/24),k);return (m&1?-1:1)*U(i%24,k)*R(j%24,m>>1);}
 function step(x){
  let delta=-N/2;const proj=new Int8Array(6*B);
  for(let j=0;j<M;j++)for(let k=0;k<3;k++){
   let p=0,q=0;for(let l=0;l<8;l++){const v=x[j][8*k+l];delta+=v;p+=v*R(l,0);q+=v*R(l,1);}
   if(j<B){proj[6*j+2*k]=p;proj[6*j+2*k+1]=q;}else assert(p===0&&q===0,'spectator projection');
  }
  const next=[];
  for(let i=0;i<M;i++){
   const a=[0,0,0],row=modes[i];
   for(let j=0;j<B;j++)for(let k=0;k<3;k++){const z=row[3*j+k];a[k]+=(z&1?-1:1)*proj[6*j+2*k+(z>>1)];}
   next.push(Uint8Array.from({length:24},(_,l)=>{const z=delta+a[0]*U(l,0)+a[1]*U(l,1)+a[2]*U(l,2);return z?Number(z>0):x[i][l]}));
  }
  return next;
 }
 function init(x,t){return [...x.map(v=>raw(v,false)),...Array.from({length:n},(_,j)=>raw(Number(j<n-t),true)),...Array.from({length:n},()=>enc(-1)),enc(1),enc(1),...gates.map(()=>enc(1)),...Array.from({length:B-F},()=>enc(1)),...Array.from({length:M-B},(_,j)=>new Uint8Array(24).fill(j&1))];}
 function expected(x){const v=new Int8Array(F);x.forEach((b,i)=>v[I+i]=2*b-1);for(let i=0;i<gates.length;i++){const g=gates[i];v[G+i]=Math.sign(g.bias+g.parents.reduce((s,[j,w])=>s+w*v[j],0));}return Number(v[F-1]>0);}
 return {I,A,G,F,B,M,N,step,init,expected,e};
}
let seed=6523;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
let stats={fixtures:0,assignments:0,steps:0,encodedBlocks:0,literalEntries:0,blockProductEntries:0,hadamardInnerProducts:0};
for(let n=1;n<=6;n++)for(let trial=0;trial<8;trial++){
 const gates=[];const G=3*n+2,I=2*n;
 for(let g=0;g<5;g++){const ids=Array.from({length:n+g},(_,j)=>j<n?I+j:G+j-n);let a=ids[rand(ids.length)],b=ids[rand(ids.length)];const kind=rand(4);gates.push(kind===0||a===b?{parents:[[a,-1]],bias:0}:kind===3?{parents:[[a,1]],bias:0}:{parents:[[a,1],[b,1]],bias:kind===1?-1:1});}
 const z=build(n,gates);stats.fixtures++;
 for(let t=0;t<=n;t++)for(let mask=0;mask<2**n;mask++){
  const x=Array.from({length:n},(_,i)=>(mask>>i)&1),wt=x.reduce((s,v)=>s+v,0);let a=z.init(x,t);
  for(let k=0;k<=gates.length;k++){
   const old=a;a=z.step(a);stats.steps++;
   if(wt===t){for(let i=0;i<z.B;i++){assert(same(a[i],codePlus)||same(a[i],codeMinus),'encoded');stats.encodedBlocks++;}for(let i=0;i<n;i++)assert(same(a[z.I+i],x[i]?codePlus:codeMinus),'input');}
   else if(k>=1)assert(a.every(b=>b.every(v=>v===Number(wt>t))),'collapse');
   if(n===1&&trial===0){const flat=Uint8Array.from(old.flatMap(b=>Array.from(b)));for(let i=0;i<z.N;i++){let sum=0;for(let j=0;j<z.N;j++)sum+=(1+z.e(i,j))*flat[j]/2;const score=2*sum-z.N/2;assert(a[Math.floor(i/24)][i%24]===(score?Number(score>0):flat[i]),'literal');stats.literalEntries+=z.N;}}
  }
  assert(a[z.F-1][2]===(wt>t?1:wt<t?0:z.expected(x)),'output');stats.assignments++;
 }
}
// All 64 mode blocks, all ordered 4096 products, literal entries.
const e=(m,i,j)=>{const k=Math.floor(j/8),z=(m>>(2*k))&3;return (z&1?-1:1)*U(i,k)*R(j,z>>1);};
const blocks=Array.from({length:64},(_,m)=>Int8Array.from({length:576},(_,q)=>e(m,Math.floor(q/24),q%24)));
for(const a of blocks){for(let i=0;i<24;i++){let r=0,c=0;for(let j=0;j<24;j++){r+=a[24*i+j];c+=a[24*j+i];}assert(r===0&&c===0,'regular');}
for(const b of blocks)for(let i=0;i<24;i++)for(let j=0;j<24;j++){let v=0;for(let k=0;k<24;k++)v+=a[24*i+k]*b[24*k+j];assert(v===0,'square');stats.blockProductEntries++;}}
for(const M of [32,64,128])for(let i=0;i<M;i++)for(let j=0;j<M;j++){let s=0;for(let k=0;k<M;k++)s+=parity(k&i)===parity(k&j)?1:-1;assert(s===(i===j?M:0),'hadamard');stats.hadamardInnerProducts++;}
console.log(JSON.stringify(stats));
