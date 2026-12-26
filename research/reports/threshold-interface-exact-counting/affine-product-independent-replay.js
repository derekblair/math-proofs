/* Seeded exact checks of balanced affine product restrictions. */
let seed=178501;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>7)%n;
function pc(v){let k=0;while(v){v&=v-1;k++}return k}
function span(B){let a=[0];for(const x of B)a=a.concat(a.map(v=>v^x));return a;}
function indep(n,k){const V=new Set([0]),out=[];while(out.length<k){const v=rnd(1<<n);if(V.has(v))continue;out.push(v);for(const u of [...V])V.add(u^v);}return out;}
function piv(B,n){const a=B.slice(),cols=[];let k=0;for(let b=0;b<n;b++){const i=a.findIndex((v,i)=>i>=k&&(v>>b&1));
 if(i>=0){[a[k],a[i]]=[a[i],a[k]];for(let j=k+1;j<a.length;j++)if(a[j]>>b&1)a[j]^=a[k];cols.push(b);k++;}
}return cols;}
const stats={layouts:0,windows:0,samples:0,success:0,affineQueries:0,parameterAssignments:0};
for(let n=14;n<=19;n++)for(let j=0;j<40;j++){
 const l=2+rnd(Math.min(4,Math.floor(n/3))-1),d=1+rnd(n-l-8),A=n>>1,L=l>>1;
 const W=indep(n,d),J=piv(W,n),Q=span(W),orders=[];
 for(let s=0;s<n;s++){const a=Array.from({length:n},(_,i)=>(i+s)%n),yes=J.filter(i=>a.slice(0,A).includes(i)).length;
  orders.push({a,yes});stats.windows++;}
 const best=orders.find(o=>Math.abs(2*o.yes-d)<=2);if(!best||J.length!==d)throw Error("pivot balance");
 const {a,yes}=best,embed=(m,off,len)=>a.slice(off,off+len).reduce((s,i,k)=>s+((m>>k&1)?1<<i:0),0);
 if(yes+L-A>-2||d-yes+l-L-(n-A)>-2||d+l-n>-8)throw Error("union exponents");
 for(let draw=0;draw<12;draw++){
  const H0=indep(A,L),H1=indep(n-A,l-L),H=[...H0.map(x=>embed(x,0,A)),...H1.map(x=>embed(x,A,n-A))];
  const set=new Set(span(H));const rankOK=piv([...H,...W],n).length===H.length+d;
  if(rankOK!==Q.every(x=>!x||!set.has(x)))throw Error("transversality");
  stats.samples++;stats.success+=+rankOK;
  if(draw>1)continue;
  const z0=rnd(1<<A),z1=rnd(1<<(n-A)),mask0=1<<A,mask1=1<<(n-A);
  const match=(x,z,H)=>H.every(v=>!(pc((x^z)&v)&1));
  const Y0=Array.from({length:mask0},(_,i)=>i).filter(i=>match(i,z0,H0)),Y1=Array.from({length:mask1},(_,i)=>i).filter(i=>match(i,z1,H1));
  const B0=Y0.filter(i=>match(i,0,H0)),B1=Y1.filter(i=>match(i,0,H1));
  if(Y0.length*Y1.length!==(1<<(n-l))||Math.abs(Math.log2(Y0.length)-Math.log2(Y1.length))>1)throw Error("factor dimensions");
  // Independently use the exact nullspace parameterization, then freeze a parameter in each bag.
  const basis=(a,n)=>{let b=[],spanSet=new Set([0]);for(const x of a)if(!spanSet.has(x)){b.push(x);for(const y of [...spanSet])spanSet.add(y^x);}return b;};
  const F0=basis(Array.from({length:mask0},(_,i)=>i).filter(i=>match(i,0,H0)),A),F1=basis(Array.from({length:mask1},(_,i)=>i).filter(i=>match(i,0,H1)),n-A);
  const X=span(F0.slice(1)).map(x=>x^z0^F0[0]),Y=span(F1.slice(1)).map(x=>x^z1);
  for(const x of X){if(!match(x,z0,H0))throw Error("fixed param A");for(const y of Y)if(!match(y,z1,H1))throw Error("fixed param B");}
  const u=Array.from({length:n},()=>rnd(19)-9),v=Array.from({length:n},()=>rnd(19)-9),p=rnd(15)-7,q=rnd(15)-7;
  const val=(F,x)=>F.reduce((s,w,i)=>s+((x>>i&1)?w:0),0);
  const R=Y.map(y=>embed(y,A,n-A)).map(y=>[val(u,y),val(v,y)]);
  let lit=0,count=0;for(const x of X){const m=embed(x,0,A);for(const y of Y){lit+=+(val(u,m|embed(y,A,n-A))>=p&&val(v,m|embed(y,A,n-A))>=q);}
   const a=p-val(u,m),b=q-val(v,m);count+=R.filter(([u,v])=>u>=a&&v>=b).length;}
  if(lit!==count)throw Error("factorized threshold join");stats.affineQueries++;stats.parameterAssignments+=X.length*Y.length;
 }
 stats.layouts++;
}
console.log(JSON.stringify(stats));