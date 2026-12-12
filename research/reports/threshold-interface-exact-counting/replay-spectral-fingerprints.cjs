'use strict';
console.log((() => {
const check=(b,h)=>{if(!b)throw Error(h)};
const bit=x=>{let q=0;for(;x;x&=x-1)q^=1;return q;};
const wd=x=>x?32-Math.clz32(x):0;
function rem(a,b){for(let p=wd(b);wd(a)>=p;)a^=b<<(wd(a)-p);return a;}
function gf(k){
 let f;for(let h=(1<<k)|1;h<1<<(k+1);h+=2){
  let yes=true;for(let d=2;d<1<<(Math.floor(k/2)+1);d++)if(rem(h,d)===0){yes=false;break;}
  if(yes){f=h;break;}
 }
 check(f,'field');
 const mul=(a,b)=>{let q=0;for(let i=0;i<k;i++)if(b>>i&1)q^=a<<i;return rem(q,f)};
 return mul;
}
function wht(x){
 const a=x.slice();for(let k=1;k<a.length;k*=2)for(let j=0;j<a.length;j+=2*k)for(let t=0;t<k;t++){
  const p=a[j+t],q=a[j+t+k];a[j+t]=p+q;a[j+t+k]=p-q;
 }return a;
}
let seed=0xda789123;const rnd=m=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%m};
let buckets=0,lookup=0,fixtures=0,heavyDense=0,exactCodes=0,falseCandidates=0,pairChecks=0;
function checkCode(A,coeff,n,vals){
 const T=A.length,basis=new Map(),deps=[];
 for(let i=0;i<T;i++){let row=A[i],z=1<<i;while(row){const p=row&-row,d=basis.get(p);if(!d){basis.set(p,[row,z]);break;}row^=d[0];z^=d[1];}if(!row)deps.push(z);}
 const m=T>>1,mask=(1<<m)-1,lists=new Map(),
 syndrome=z=>deps.reduce((s,d,i)=>s|bit(d&z)<<i,0);
 const score=(z,a,b)=>{let s=0n;for(let j=a;j<b;j++)s+=(z>>j&1)?-coeff[j]:coeff[j];return s;};
 for(let y=0;y<1<<(T-m);y++){const z=y<<m,u=syndrome(z);if(!lists.has(u))lists.set(u,[]);lists.get(u).push(score(z,m,T));}
 for(const M of lists.values())M.sort((a,b)=>a<b?-1:a>b?1:0);
 const thresholds=[-5,-1,0,1,7].map(x=>BigInt(x)*(1n<<BigInt(n)));
 for(const t of thresholds){
  let N=0;
  for(let x=0;x<=mask;x++){
   const z=syndrome(x),M=lists.get(z),target=t-score(x,0,m);
   if(!M)continue;let l=0,r=M.length;
   while(l<r){const q=(l+r)>>1;if(M[q]<target)l=q+1;else r=q;}
   N+=M.length-l;
  }
  check(N*(1<<(n-basis.size))===vals.filter(x=>x>=t/(1n<<BigInt(n))).length,'syndrome count incl tie');
  exactCodes++;
 }
}
for(let rep=0;rep<28;rep++){
 const n=5+rep%3,L=1<<n,t=rep<22?2+rep%6:14+rep%4,Q=1<<Math.ceil(Math.log2(rep<22?n*(t+1)+1:16*n+1)),k=Math.log2(Q),mul=gf(k);
 const truth=new Map();
 while(truth.size<t){const a=1+rnd(L-1);if(!truth.has(a)){let c=rep>=22&&truth.size===0?100:1+rnd(11);truth.set(a,BigInt(rnd(2)?c:-c));}}
 const gates=[];
 for(const[a,c]of truth){gates.push([0,0,c]);for(let j=1;j<wd(a)+1;j++)if(j<=bitCount(a))gates.push([a,j,(j&1)?-2n*c:2n*c]);}
 function bitCount(a){let q=0;for(;a;a&=a-1)q++;return q;}
 const vals=Array.from({length:L},(_,x)=>[...truth.entries()].reduce((s,[a,c])=>s+(bit(a&x)?-c:c),0n));
 const indicators=Array.from({length:L},(_,x)=>gates.map(([a,j])=>bitCount(a&x)>=j?1n:0n));
 for(let x=0;x<L;x++)check(vals[x]===gates.reduce((s,g,j)=>s+g[2]*indicators[x][j],0n),'parity as LTF sum');
 const hat=wht(vals);
 const C=Array.from({length:L},(_,v)=>vals.reduce((s,x,i)=>s+x*vals[i^v],0n));
 // Independently expand the product of two LTF indicator sums at shifts.
 for(let vv=0;vv<5;vv++){
  const v=rnd(L);let j=0n;
  for(let a=0;a<gates.length;a++)for(let b=0;b<gates.length;b++){
   let u=0n;for(let x=0;x<L;x++)u+=indicators[x][a]*indicators[x^v][b];
   j+=u*gates[a][2]*gates[b][2];pairChecks++;
  }
  check(j===C[v],'expanded covariance');
 }
 const out=new Set();
 for(let seed=0;seed<Q;seed++){
  const H=x=>{let q=0;for(let c=Math.ceil(n/k)-1;c>=0;c--)q=mul(q,seed)^((x>>(c*k))&(Q-1));return q;};
  const cols=Array.from({length:n},(_,i)=>H(1<<i));
  const rows=Array.from({length:Q},(_,m)=>cols.reduce((s,c,i)=>s|(bit(c&m)<<i),0));
  const energies=wht(rows.map(v=>C[v]));
  const bitMom=Array.from({length:n},(_,i)=>wht(rows.map(v=>C[v^(1<<i)])));
  for(let z=0;z<Q;z++){
   const want=hat.reduce((s,c,a)=>H(a)===z?s+c*c:s,0n);
   check(BigInt(L)*energies[z]===BigInt(Q)*want,'exact bucket energy');
   if(!want)continue;
   let a=0;for(let i=0;i<n;i++)if(bitMom[i][z]<0n)a|=1<<i;
   if(hat[a])out.add(a);else falseCandidates++;
   buckets++;
  }
 }
 if(rep<22)check(out.size===truth.size&&[...out].every(a=>hat[a]===BigInt(L)*truth.get(a)),'exact support recovery');
 else {
  const total=hat.reduce((a,b)=>a+b*b,0n);
  for(let i=0;i<L;i++)if(4n*hat[i]*hat[i]>=total){check(out.has(i),'heavy recovery in dense spectrum');heavyDense++;}
 }
 lookup+=out.size;fixtures++;
 if(rep<22)checkCode([...out],[...out].map(a=>hat[a]),n,vals);
}
return {fixtures,buckets,lookup,exactCodes,heavyDense,falseCandidates,pairChecks};
})());
