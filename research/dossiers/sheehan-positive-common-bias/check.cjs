'use strict';
function family(root,mode){
 const N=384,H=Array.from({length:N},()=>new Set()),edge=(u,v)=>{if(u===v||Math.min((u-v+N)%N,(v-u+N)%N)===1)throw Error('red overlap');H[u].add(v);H[v].add(u)};
 for(let block=0;block<4;block++){
  const start=96*block,target=block<2?0:1,B=[],A=[];
  for(let i=start;i<start+96;i++)(i%2===target?B:A).push(i);
  const b=B[8],w=[b-1,b+1],u=B.slice(0,16);for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)if((i^1)!==j)edge(u[i],u[j]);
  for(let t=0;t<2;t++){const xs=B.slice(16*(t+1),16*(t+2));for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)if(!((i<14&&j<14&&Math.min(j-i,14-j+i)===1)||(i===14&&j===15)))edge(xs[i],xs[j]);for(let i=0;i<14;i++)edge(w[t],xs[i]);}
  const a=A.filter(x=>!w.includes(x));for(let i=0;i<a.length;i++)for(let d=1;d<=7;d++)edge(a[i],a[(i+d)%a.length]);
 }
 if(H.some(x=>x.size!==14))throw Error('degree');
 const atoms=new Map(),end=new Map(),parity=1-root%2;
 for(let i=0;i<N;i++){
  const original=[i,...H[i]],hit=mode!=='global'&&original.includes(root),D=hit?original.filter(v=>v!==root):original;
  if(mode==='terminal'&&!hit)continue;
  const z=D.filter(x=>x%2===parity).sort((a,b)=>a-b), Z=new Set(z), a=D.filter(x=>x%2!==parity);
  const g=a.map(v=>[(v+N-1)%N,(v+1)%N].filter(x=>!Z.has(x)));
  if(g.some(x=>!x.length))continue;
  const R=new Set();function grow(){
   const e=g.find(e=>!e.some(v=>R.has(v)));
   if(!e){if([...R].some(v=>!g.some(e=>e.filter(a=>R.has(a)).length===1&&e.includes(v))))return;
   const y=[...R].sort((a,b)=>a-b);(hit?end:atoms).set(z.join(',')+'|'+y.join(','),{z,y});return;}
   for(const v of e){R.add(v);grow();R.delete(v)}
  }grow();
 }
 return [[...atoms.values()],[...end.entries()].filter(([key])=>!atoms.has(key)).map(([,v])=>v)];
}

function work(root,p=3n,q=7n,den=10n){
 const [A]=family(root,'global'),Q=1n<<52n, N=384;
 const pr=({z,y})=>[q**BigInt(z.length)*p**BigInt(y.length),den**BigInt(z.length+y.length)];
 const probs=A.map(pr), lens=x=>x.z.length+x.y.length;
 const power=(b,k)=>b**BigInt(k), ceil=(a,b)=>(a+b-1n)/b;
 let W=A.map(()=>0n);
 function totals(w){const Z=Array(N).fill(0n),Y=Array(N).fill(0n);A.forEach(({z,y},i)=>{for(const v of z)Z[v]+=w[i];for(const v of y)Y[v]+=w[i]});return[Z,Y]}
 function phi({z,y},[Z,Y]){let prod=1n;for(const i of z)prod*=Q+Y[i];for(const i of y)prod*=Q+Z[i];return prod}
 function step(w){const sums=totals(w);return A.map((x,i)=>{const[n,d]=probs[i];return n*phi(x,sums)/((d-n)*power(Q,lens(x)-1))})}
 function check(w){
  const sums=totals(w);let min=null;
  for(let i=0;i<A.length;i++){const x=A[i],[n,d]=probs[i];const rhs=(d-n)*w[i]*power(Q,lens(x)-1),lhs=n*phi(x,sums);
   if(rhs<=lhs)return null;
   const gap=(rhs-lhs)*1000000n/rhs;if(min===null||gap<min)min=gap;
  }
  let failPPM=0n,worst=-1,atoms=0;
  for(let r=root;r<N;r+=2){
   const [,B]=family(r,'terminal');
   const max=Math.max(...B.map(lens),0),total=power(den*Q,max);let failure=0n;
   for(const x of B){const [n]=pr(x);failure+=n*phi(x,sums)*power(den*Q,max-lens(x))}
   if(failure>=total)return null;
   const ppm=ceil(failure*1000000n,total);if(ppm>failPPM){failPPM=ppm;worst=r;atoms=B.length;}
  }
  return {root,global:A.length,roots:192,worstRoot:worst,worstTerminalAtoms:atoms,round,scale:scaleFn,worstSlackPPM:Number(min),terminalFailureUpperPPM:Number(failPPM)};
 }
 let round,scaleFn=1005;
 for(round=1;round<=100;round++){
  W=step(W).map(x=>ceil(x*BigInt(scaleFn),1000n)+1n);if(W.some(w=>w>=Q))break;
  if(round%10!==0)continue;
  const ans=check(W);if(ans)return ans;
 }
 return null;
}

const out=[0,1].map(r=>work(r,3001n,7001n,10000n));
if(out.some(x=>!x||x.roots!==192||x.terminalFailureUpperPPM>=175000))throw Error('unverified root class');
console.log(JSON.stringify(out));
