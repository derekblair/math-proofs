/* Exact integer replay of the one-exception threshold-circuit reduction. */
let seed=788111;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>9)%n;
const abs=x=>x<0n?-x:x,wgt=(x,i)=>BigInt(x>>i&1),sum=(a,b)=>a+b;
const grade=(x,n)=>{let t=0;for(let i=0;i<n;i++)t+=x>>i&1;return t};
const affine=(g,x)=>g.a.reduce((z,a,i)=>z+a*wgt(x,i),0n)-g.b;
const sat=(v,strict)=>strict?v>0n:v>=0n;
let fixtures=0,layers=0,literal=0,lifted=0,small=0,unguarded=0,influenceCoordinates=0;
for(let n=1;n<=10;n++)for(let f=0;f<25;f++) {
 const m=1+rnd(8),N=1<<n,r=Math.ceil(Math.log2(n+1)),Kpad=1<<r,T0=BigInt(rnd(61)-30);
 const orig=Array.from({length:m},()=>({a:Array.from({length:n},()=>BigInt(rnd(101)-50)),b:BigInt(rnd(101)-50),c:BigInt(rnd(15)-7),strict:!!rnd(2)}));
 const G=orig.map(g=>g.c<0n?{a:g.a.map(a=>-a),b:-g.b,c:-g.c,strict:!g.strict}:g);
 const T=T0-orig.reduce((s,g)=>s+(g.c<0n?g.c:0n),0n),W=G.reduce((z,g)=>z+g.c,0n);
 const expect=Array.from({length:N},(_,x)=>orig.reduce((z,g)=>z+(sat(affine(g,x),g.strict)?g.c:0n),0n)>=T0);
 fixtures++;if(T<=0n||T>W){if(!expect.every(b=>b===(T<=0n)))throw Error('constant');continue}
 const B=G.reduce((z,g)=>{const b=g.a.map(abs).reduce(sum,abs(g.b));return b>z?b:z;},0n);
 const K=(B+1n)*(1n<<80n),L=W+1n;
 const transformed=(x,P,t)=>G.reduce((z,g)=>z+(sat(affine(g,x)+K*BigInt(P-t),g.strict)?g.c:0n),0n);
 for(let t=0;t<=n;t++){
   layers++;
   for(let x=0;x<N;x++){
     const p=grade(x,n),s=transformed(x,p,t);
     if((s>=T)!==(p>t||p===t&&expect[x]))throw Error('unguarded slice');
     const a=s+(p<=t?L:0n)>=L+T,b=s-(p>t?L:0n)>=T,e=p===t&&expect[x];
     if(a!==e||b!==e)throw Error('layer threshold');
     if(p<t&&s!==0n||p>t&&s!==W)throw Error('off-layer saturation');
     literal++;
   }
 }
 let off=0,shiftedCount=0;
 for(let x=0;x<N;x++){
  let found=0;
  for(let y=0;y<Kpad;y++){
   const p=grade(x,n)+y,s=transformed(x,p,n);
   off+=+(p>n);shiftedCount+=+(s>=T);unguarded++;
   const a=s+(p<=n?L:0n)>=L+T,b=s-(p>n?L:0n)>=T,e=p===n&&expect[x];
   if(a!==e||b!==e)throw Error('parsimonious');found+=+a;lifted++;
  }
  if(found!==+expect[x])throw Error('extension');
 }
 if(off!==N*(Kpad-1-n)+n*N/2||shiftedCount-off!==expect.filter(Boolean).length)throw Error('count offset');
 for(const g of G)for(const a of g.a){
   const shifted=K+a;
   if(shifted<=0n||abs(shifted-K)*(1n<<80n)>=K)throw Error('relative coefficient');
   small++;
 }
}
for(let n=1;n<=6;n++)for(let s=1;s<=5;s++){
  const r=Math.ceil(Math.log2(n+1)),total=n+r+s,N=1<<total,nmask=(1<<n)-1,ymask=(1<<r)-1;
  const guard=x=>grade(x&nmask,n)+(x>>n&ymask)+(n+1)*grade(x>>(n+r),s)<=n;
  const vals=Array.from({length:N},(_,x)=>guard(x)); let a=0;
  for(let i=0;i<total;i++){
   const k=vals.reduce((c,v,x)=>c+(v!==vals[x^(1<<i)]),0);
   if(i<n&&k*(1<<(r+s))!==N||i>=n&&i<n+r&&k*(1<<s)>N||i>=n+r&&k*(1<<(s-1))>N)throw Error("guard influence");a+=k;influenceCoordinates++;
  }
  if(a*(1<<(r+s))>N*(n+(r+2*s)*(1<<r)))throw Error("total influence");
}
console.log(JSON.stringify({fixtures,layers,literal,lifted,small,unguarded,influenceCoordinates}));