const assert=(b,m)=>{if(!b)throw Error(m)};
let seed=271828;const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/2**32};
const pick=(n)=>Math.floor(rng()*n);
function build(n,layers,near=10n**12n,stable=false){
 const d=layers.length, V=[{l:-1,kind:'anchor'}];
 for(let i=0;i<n;i++)V.push({l:0,kind:'input'});
 for(let i=0;i<n;i++)V.push({l:0,kind:'pad'});
 let prev=Array.from({length:n},(_,i)=>1+i);const edges=[];
 for(let i=1;i<=n;i++)edges.push([i,0,-1n,2n]);
 for(let i=n+1;i<=2*n;i++)edges.push([i,0,2n,1n]);
 for(let l=1;l<=d;l++){const next=[];for(const g of layers[l-1]){const id=V.length;V.push({l,kind:'gate'});next.push(id);let b=1n-2n*BigInt(g.t);
  for(let j=0;j<prev.length;j++){let w=BigInt(g.w[j]);if(l===1&&!stable)w*=2n;else b+=w;if(w)edges.push([id,prev[j],4n*w,1n]);}
  if(b)edges.push([id,0,4n*b,1n]);
 }prev=next;}
 const abs=x=>x<0n?-x:x;const B=16n*(1n+edges.reduce((s,e)=>s+abs(e[2]),0n));
 const D=V.map(v=>B**BigInt(d+1-v.l)), S=D.map(x=>x*x), m=V.length,N=2*m;
 const A=Array.from({length:m},(_,i)=>Array.from({length:m},(_,j)=>i===j?S[i]:0n));
 for(const [i,j,c,q] of edges){const e=c*S[i]/q;A[i][j]+=e;A[j][i]+=e;}
 // Normalized diagonal dominance, exact rational clearing: D_i D_j denominators powers of B.
 let normalizedChecks=0;
 const common=D[0]*D[0];
 for(let i=0;i<m;i++){let sum=0n;for(let j=0;j<m;j++)if(i!==j)sum+=abs(A[i][j])*(common/(D[i]*D[j]));assert(sum<common,'positive definite');normalizedChecks++}
 const E=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>A[i>>1][j>>1]*((i^j)&1?-1n:1n)));
 const norm=E.reduce((mx,row)=>{const r=row.reduce((s,e)=>s+abs(e),0n);return r>mx?r:mx},0n);
 const K=near*(norm+1n), M=E.map((row,i)=>row.map((v,j)=>K+v+(i===j?1n:0n))),den=BigInt(N)*K+1n;
 for(let i=0;i<N;i++){assert(M[i].every((v,j)=>v>0n&&v===M[j][i]),'positive symmetric');assert(M[i].reduce((a,b)=>a+b,0n)===den,'stochastic');}
 return{n,d:stable?d+1:d,N,m,V,M,den,normalizedChecks,output:prev[0]*2,E,A,B,K,stable};
}
function target(layers,x){for(const l of layers)x=l.map(g=>Number(g.w.reduce((s,w,j)=>s+w*x[j],0)>=g.t));return x[0]}
function run(C,layers,x,t){const{n,d,N,M,den,output}=C,v=Array(N).fill(0);v[0]=1;
 for(let i=0;i<n;i++)v[2+2*i]=x[i];for(let j=0;j<2*n-t;j++)v[2+2*n+j]=1;for(let i=2+4*n;i<N;i+=2)v[i+1]=1;
 let a=v,checks=0;for(let s=0;s<d;s++){a=M.map(row=>{const v2=2n*row.reduce((p,w,j)=>p+w*BigInt(a[j]),0n);assert(v2!==den,'tie');checks++;return Number(v2>den)});
 let wt=x.reduce((p,w)=>p+w,0);
 if(wt===t){for(let j=0;j<N;j+=2)assert(a[j]+a[j+1]===1,'balanced');assert(a[0]===1,'anchor');}
 else assert(a.every(b=>b===Number(wt>t)),'off slice');}
 let wt=x.reduce((p,w)=>p+w,0),want=wt===t?target(layers,x):Number(wt>t);assert(a[output]===want,'target');
 if(C.stable){const next=M.map(row=>Number(2n*row.reduce((p,w,j)=>p+w*BigInt(a[j]),0n)>den));assert(next.every((b,i)=>b===a[i]),'fixed point');checks+=N;}return checks}
let total=0,fixtures=0,assignments=0,normal=0;for(let f=0;f<72;f++){const n=2+pick(5),d=1+pick(4),L=[];let w=n;
 for(let l=0;l<d;l++){const m=l===d-1?1:1+pick(4),l0=[];for(let i=0;i<m;i++)l0.push({w:Array.from({length:w},()=>pick(15)-7),t:pick(21)-10});L.push(l0);w=m;}
 for(const stable of [false,true]){const C=build(n,L,10n**12n,stable);normal+=C.normalizedChecks;for(let t=0;t<=n;t++)for(let x=0;x<1<<n;x++){const v=Array.from({length:n},(_,i)=>x>>i&1);total+=run(C,L,v,t);assignments++}fixtures++;}
}
console.log({fixtures,assignments,thresholdChecks:total,normalizedChecks:normal});