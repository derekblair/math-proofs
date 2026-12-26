/* Exact finite replay of Fourier-span discovery for a signed sum of thresholds. */
const pop=x=>{let p=0;while(x){x&=x-1;p^=1}return p};
const sum=(a,b)=>a+b;
const weights=(w,k)=>Array.from({length:1<<k},(_,mask)=>w.reduce((v,x,i)=>v+((mask>>i&1)?x:0),0));
const gval=(g,x)=>g.w.reduce((a,v,i)=>a+((x>>i&1)?v:0),0)>=g.b?g.c:0n;
function tr(g,v){return {w:g.w.map((x,i)=>v>>i&1?-x:x),b:g.w.reduce((a,x,i)=>a-(v>>i&1?x:0),g.b),c:g.c}}
function lb(a,x){let l=0,r=a.length;while(l<r){const m=(l+r)>>1;if(a[m]<x)l=m+1;else r=m}return l}
function joint(a,b,k,character=0){const A=weights(a.w.slice(0,k),k), B=weights(b.w.slice(0,k),k);
 const t=a.w.length-k,C=weights(a.w.slice(k),t),D=weights(b.w.slice(k),t);
 const yy=[...new Set(B)].sort((x,y)=>x-y),F=Array(yy.length+1).fill(0);
 const pts=A.map((x,i)=>[x,B[i],pop(i&character)?-1:1]).sort((p,q)=>q[0]-p[0]);
 const qs=C.map((x,i)=>[a.b-x,b.b-D[i],pop(i&(character>>k))?-1:1]).sort((p,q)=>q[0]-p[0]);
 let used=0,total=0,out=0;
 for(const [x,y,w] of qs){while(used<pts.length&&pts[used][0]>=x){
  const [_,b,sgn]=pts[used++];total+=sgn;for(let u=lb(yy,b)+1;u<F.length;u+=u&-u)F[u]+=sgn;
 }let p=0;for(let u=lb(yy,y);u;u-=u&-u)p+=F[u];out+=w*(total-p);}
 return BigInt(out);
}
function corr(gs,v,k){return gs.reduce((s,a)=>gs.reduce((r,b)=>r+a.c*b.c*joint(a,tr(b,v),k),s),0n)}
function partial(gs,a,k,n){const l=n-k,out=Array(1<<l).fill(0n);
 for(const g of gs){const L=weights(g.w.slice(0,k),k).map((x,i)=>[x,pop(i&a)?-1:1]).sort((p,q)=>p[0]-q[0]);
  const P=Array(L.length+1).fill(0);for(let i=L.length;i--; )P[i]=P[i+1]+L[i][1];
  const v=L.map(p=>p[0]);weights(g.w.slice(k),l).forEach((x,i)=>{out[i]+=g.c*BigInt(P[lb(v,g.b-x)])});
 }return out;
}
function replicated(gs,a,k,n,v) {
 const Z=Array(k).fill(0),shift=(v>>k)<<k,character=a|(a<<k),mid=(n+k)>>1;
 return gs.reduce((s,g)=>gs.reduce((r,h0)=>{
  const h=tr(h0,shift),L={...g,w:[...g.w.slice(0,k),...Z,...g.w.slice(k)]};
  const R={...h,w:[...Z,...h.w]};
  return r+g.c*h.c*joint(L,R,mid,character);
 },s),0n);
}
function optimizedPartial(gs,a,k,n){
 const s=Math.min(k,(n+1)>>1),p=k-s,t=n-k,out=Array(1<<t).fill(0n);
 const xmask=(1<<s)-1, pmask=(1<<p)-1;
 for(const g of gs){
  const l=weights(g.w.slice(0,s),s).map((x,i)=>[x,pop(i&a)?-1:1]).sort((p,q)=>p[0]-q[0]);
  const v=l.map(q=>q[0]),P=Array(v.length+1).fill(0);
  for(let i=v.length;i--;)P[i]=P[i+1]+l[i][1];
  weights(g.w.slice(s),n-s).forEach((x,i)=>{
   const z=i>>p,w=pop((i&pmask)&(a>>s))?-1:1;out[z]+=BigInt(w*P[lb(v,g.b-x)])*g.c;
  });
 }return out;
}
function coeff(gs,f,n){const k=n>>1;return partial(gs,f&((1<<k)-1),k,n).reduce((z,x,i)=>z+(pop(i&(f>>k))?-x:x),0n)}
function energy(gs,a,k,v,n,mode,cache){const l=n-k, mask=(1<<k)-1;
 if(mode===0){let q=0n;const C=s=>{if(!cache.has(s))cache.set(s,corr(gs,s,n>>1));return cache.get(s)};
  for(let z=0;z<1<<k;z++){const x=C(z)-C(z^v);q+=pop(a&z)?-x:x}return q<<BigInt(l-1);
 }
 if(mode===3){const q=replicated(gs,a,k,n,0)-(pop(a&v)?-1n:1n)*replicated(gs,a,k,n,v);return q<<BigInt(l-1);}
 if(mode===1){const G=optimizedPartial(gs,a,k,n),R=v>>k,sign=pop(a&v)?1n:-1n;
  return G.reduce((z,x,i)=>z+x*(x+sign*G[i^R]),0n)<<BigInt(l-1);
 }
 let q=0n;for(let f=0;f<1<<l;f++){const j=a|(f<<k);if(pop(j&v)){const x=coeff(gs,j,n);q+=x*x}}return q;
}
function add(B,x){for(let i=B.length;i--; )if(x>>i&1){if(B[i])x^=B[i];else{B[i]=x;return true}}return false}
function span(gs,n,cache){const B=Array(n).fill(0);for(;;){
 let v=0;
 for(let j=0;j<n;j++)if(!B[j]){let w=1<<j;for(let i=j+1;i<n;i++)if(B[i]&&pop(B[i]&w))w|=1<<i;
  if(energy(gs,0,0,w,n,0,cache)){v=w;break}
 }
 if(!v)return B;
 let a=0;for(let k=1;k<=n;k++){const mode=3*k<=n?3:k<n?1:2;
 if(!energy(gs,a,k,v,n,mode,cache))a|=1<<(k-1);
 }if(!add(B,a))throw Error("no rank gain");
}}
let seed=117822;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
const counts={tests:0,values:0,energyQueries:0,replicatedQueries:0,correlations:0,rankDeficient:0};
for(let n=5;n<=10;n++)for(let i=0;i<8;i++){
 const N=1<<n, gs=Array.from({length:3+rnd(4)},()=>({w:Array.from({length:n},()=>rnd(9)-4),b:rnd(15)-7,c:BigInt(rnd(11)-5)}));
 if(i%2===0)for(const g of gs)g.w[n-1]=g.w[n-2]=0;
 if(i%4===1){const g=gs[0];gs.push({...g,c:-g.c});for(const p of gs.slice(1,3))p.w[n-1]=0;}
 const values=Array.from({length:N},(_,x)=>gs.map(g=>gval(g,x)).reduce(sum,0n)), F=values.slice();
 for(let j=1;j<N;j*=2)for(let a=0;a<N;a+=2*j)for(let b=a;b<a+j;b++){const p=F[b],q=F[b+j];F[b]=p+q;F[b+j]=p-q}
 const G=Array(n).fill(0),cache=new Map();F.forEach((v,f)=>{if(v)add(G,f)});
 const B=span(gs,n,cache);if(G.filter(Boolean).length!==B.filter(Boolean).length)throw Error("rank");
 for(const b of G)if(b&&add(B,b))throw Error("row span");
 for(let q=0;q<8;q++){const k=1+rnd(n-1),a=rnd(1<<k),v=rnd(N),want=F.reduce((z,x,f)=>(f&((1<<k)-1))===a&&pop(f&v)?z+x*x:z,0n);
  if(energy(gs,a,k,v,n,0,cache)!==want||energy(gs,a,k,v,n,1,cache)!==want||energy(gs,a,k,v,n,2,cache)!==want)throw Error("energy");
  if(k<=Math.floor(n/3)){
   if(energy(gs,a,k,v,n,3,cache)!==want)throw Error("replicated energy");counts.replicatedQueries++;
  }
  counts.energyQueries+=3;
 }
 for(const [v,c] of cache){if(c!==values.reduce((z,x,i)=>z+x*values[i^v],0n))throw Error("correlation");counts.correlations++;}
 counts.tests++;counts.values+=N;counts.rankDeficient+=+(G.filter(Boolean).length<n);
}
console.log(JSON.stringify(counts));