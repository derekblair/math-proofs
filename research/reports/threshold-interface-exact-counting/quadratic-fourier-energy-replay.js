/* Exact reference replay for tiled and replicated quadratic Fourier energy. */
const parity=x=>{let p=0;while(x){x&=x-1;p^=1}return p;};
const sign=x=>parity(x)?-1n:1n;
let seed=1101721;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>9)%n;
function term(n,q){return {w:BigInt(rnd(13)-6),g:Array.from({length:q},()=>({b:BigInt(rnd(11)-5),strict:!!rnd(2),M:Array.from({length:n},(_,i)=>Array.from({length:n-i},()=>BigInt(rnd(9)-4)))})),f:Array.from({length:1<<q},()=>!!rnd(2))};}
function mappedGate(g,source,move,bag,i,j,k){
 const VAR=g.M.length,P=[0n,0n,0n],valid=[];
 for(let p=0;p<VAR;p++){const a=source[p],s=bag[a]; valid.push(((s[0]===0?i:s[0]===1?j:k)>>s[1]&1)^(move>>p&1));}
 // Explicitly sum three pair tables; the constant and within-bag terms are charged once.
 for(let p=0;p<VAR;p++)if(valid[p])for(let r=p;r<VAR;r++)if(valid[r]){
  const a=bag[source[p]][0],b=bag[source[r]][0],Q=a+b;
  P[a===b?(a===2?0:a===1?1:2):(Q===1?2:Q===2?0:1)]+=g.M[p][r-p];
 }const s=P[0]+P[1]+P[2];return g.strict?s>g.b:s>=g.b;
}
function label(t,src,move,bag,i,j,k){return t.f[t.g.reduce((v,g,h)=>v+((mappedGate(g,src,move,bag,i,j,k)?1:0)<<h),0)];}
function oracle(ts,n,k,a,v,tiled,count){
 const t=Math.min(k,Math.floor(n/3)),l=Math.floor((n-t)/2),r=n-t-l;
 if(tiled){
  const g=Array(1<<(n-k)).fill(0n),mask=(1<<t)-1,src=Array.from({length:n},(_,i)=>i);
  const bag=src.map(i=>i<t?[2,i]:i<t+l?[0,i-t]:[1,i-t-l]);
  for(let bs=0;bs<1<<Math.max(0,l-t);bs++)for(let bt=0;bt<1<<Math.max(0,r-t);bt++)
  for(let ii=0;ii<1<<Math.min(l,t);ii++)for(let jj=0;jj<1<<Math.min(r,t);jj++){
   const i=(bs<<t)|ii,j=(bt<<t)|jj,x=(i|(j<<l))<<t,z=x>>k;
   for(const T of ts){let pos=0n,neg=0n;
    for(let c=0;c<=mask;c++)if(label(T,src,0,bag,i,j,c)){if(parity(c&a))neg++;else pos++;}
    g[z]+=T.w*sign(x&a)*(pos-neg);}
   count.tiles++;
  }const phase=sign(v&a),vz=v>>k;
  return g.reduce((s,u,z)=>s+u*(u-phase*g[z^vz]),0n);
 }
 const m=n+k,h=Math.floor(m/3);
 const bag=Array.from({length:m},(_,p)=>p<h?[0,p]:p<2*h?[1,p-h]:[2,p-2*h]);
 const L=Array.from({length:n},(_,p)=>p<k?p:p+k);
 const R=Array.from({length:n},(_,p)=>p+k);
 const C=(move)=>{
  let value=0n;
  for(let i=0;i<1<<h;i++)for(let j=0;j<1<<h;j++)for(let c=0;c<1<<(m-2*h);c++){
   const x=i|(j<<h)|(c<<(2*h)),s=sign((x^(x>>k))&a);
   for(const A of ts)if(label(A,L,0,bag,i,j,c))for(const B of ts)if(label(B,R,move,bag,i,j,c))value+=s*A.w*B.w;
   count.duplicate++;
  }return value;
 };return C(0)-sign(a&v)*C((v>>k)<<k);
}
let count={fixtures:0,checks:0,duplicate:0,tiles:0};
for(let n=4;n<=8;n++)for(let rep=0;rep<12;rep++){
 const ts=Array.from({length:1+rep%3},()=>term(n,1+rnd(3)));
 const values=Array.from({length:1<<n},(_,x)=>ts.reduce((s,t)=>s+(t.f[t.g.reduce((f,g,h)=>{
  let v=0n;for(let i=0;i<n;i++)if(x>>i&1)for(let j=i;j<n;j++)if(x>>j&1)v+=g.M[i][j-i];
  return f+(((g.strict?v>g.b:v>=g.b)?1:0)<<h);},0)]?t.w:0n),0n));
 const walsh=values.map((_,f)=>values.reduce((s,x,i)=>s+sign(f&i)*x,0n));
 for(let k=0;k<=n;k++){const a=rnd(1<<k),v=rnd(1<<n),l=n-k;
  const want=walsh.reduce((s,x,f)=>s+((f&((1<<k)-1))===a&&parity(f&v)?x*x:0n),0n);
  for(const tiled of k<=2?[true,false]:[true]){
   const e=oracle(ts,n,k,a,v,tiled,count);
   if((l===0?(e!==2n*want):(e<<BigInt(l-1))!==want))throw Error("energy "+[n,k,a,v,tiled,e,want]); count.checks++;
  }
 }count.fixtures++;
}
console.log(JSON.stringify(count));