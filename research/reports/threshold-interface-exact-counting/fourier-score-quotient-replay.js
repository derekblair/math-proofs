/* Exact finite replay of subspace table gluing. */
const pop=x=>{let p=0;while(x){x&=x-1;p^=1}return p};
function span(n,xs){const a=new Set([0]);for(const x of xs)for(const y of [...a])a.add(x^y);return a}
function extend(S,B,n){const out=B.slice();let a=span(n,out);for(const x of S)if(!a.has(x)){out.push(x);a=span(n,out)}return out}
function pt(x,B){return B.reduce((z,b,i)=>z+(pop(x&b)<<i),0)}
let seed=7112;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>10)%n;
let tests=0,assignments=0,compatible=0,fullJoint=0;
for(let n=4;n<=9;n++)for(let j=0;j<60;j++){
 const N=1<<n, L=span(n,Array.from({length:rnd(n+1)},()=>rnd(N))),R=span(n,Array.from({length:rnd(n+1)},()=>rnd(N)));
 const I=new Set([...L].filter(x=>R.has(x))), B=extend(I,[],n), LB=extend(L,B,n),RB=extend(R,B,n), Q=span(n,[...LB,...RB]);
 const l=Array.from({length:L.size},()=>rnd(41)-20),r=Array.from({length:R.size},()=>rnd(41)-20),t=rnd(41)-20;
 let brute=0;const freq=new Map();
 for(let x=0;x<N;x++){const a=pt(x,LB), b=pt(x,RB),k=a*R.size+b;
  freq.set(k,(freq.get(k)??0)+1);brute+=+(l[a]+r[b]>=t);}
 const mask=I.size-1,m=N/Q.size;let replay=0;
 for(let a=0;a<L.size;a++)for(let b=0;b<R.size;b++){
  const p=(a&mask)===(b&mask);
  if((freq.get(a*R.size+b)??0)!==(p?m:0))throw Error("multiplicity");
  if(p){compatible++;if(l[a]+r[b]>=t)replay+=m;}
 }
 if(replay!==brute)throw Error("join");
 tests++;assignments+=N;fullJoint+=+(Q.size===N);
}
console.log(JSON.stringify({tests,assignments,compatible,fullJoint}));