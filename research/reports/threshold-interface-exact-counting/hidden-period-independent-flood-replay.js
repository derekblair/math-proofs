/* Independent exact clean-slice bootstrap and exception flood replay. */
let seed=187211;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
const sign=x=>{let p=0;while(x){x&=x-1;p^=1}return p};
function span(B){let V=[0];for(const b of B)V=V.concat(V.map(v=>v^b));return V}
function basis(V){let Q=[],s=new Set([0]);for(const v of V)if(!s.has(v)){Q.push(v);s=new Set([...s,...[...s].map(w=>w^v)]);}return Q;}
const stat={fixtures:0,blockTests:0,cleanRestrictions:0,badRestrictions:0,exceptions:0,interior:0};
function verify(R,S,err,n,K){
 const N=1<<n,l=Math.ceil(Math.log2(2*K+1)),P=Array.from({length:N},(_,v)=>v).filter(v=>R.every((w,x)=>w===R[x^v]));
 const d=n-Math.log2(P.length);if((d+1)*l>n||n-l-d<l||l>n/3)throw Error("fixture");
 const raw=(v,cap=2*K+1)=>{const hits=[];for(let x=0;x<N&&hits.length<cap;x++)if(S[x]!==S[x^v])hits.push(x);return hits;};
 let Q=null;
 for(let g=0;g<=d&&!Q;g++)for(let j=0;j<=g&&!Q;j++){
  stat.blockTests++;const off=j*l,mask=((1<<l)-1)<<off,sub=Array.from({length:N},(_,v)=>v).filter(v=>!(v&mask)),sets=new Map();
  for(let c=0;c<2*K+1;c++){
   const a=c<<off,local=sub.filter(v=>sub.every(w=>S[a^w]===S[a^w^v]));
   if(err.some(x=>(x&mask)===a))stat.badRestrictions++;else stat.cleanRestrictions++;
   if(n-l-Math.log2(local.length)>g)continue;
   const id=local.join(","),q=sets.get(id)??{local,votes:0};q.votes++;sets.set(id,q);
  }
  for(const {local,votes}of sets.values())if(votes>K){const t=basis(local).slice(0,l);if(t.length===l&&t.every(v=>raw(v).length<=2*K))Q=t;}
 }
 if(!Q||!Q.every(x=>P.includes(x)))throw Error("seed failure");
 const shifts=span(Q).slice(0,2*K+1);
 const evalR=x=>{const c=new Map();for(const v of shifts){const w=S[x^v],k=(c.get(w)??0)+1;if(k>K)return w;c.set(w,k);}throw Error("majority");};
 const E=new Set();for(const v of Q)for(const x of raw(v))for(const y of [x,x^v])if(S[y]!==evalR(y))E.add(y);
 stat.interior+=err.length-E.size;
 const work=[...E];for(let i=0;i<work.length;i++)for(const v of Q){const w=work[i]^v;if(!E.has(w)&&S[w]!==evalR(w)){E.add(w);work.push(w);}}
 if(E.size!==err.length||err.some(x=>!E.has(x))||R.some((v,x)=>v!==evalR(x)))throw Error("repair");
 for(const v of [0,...Q,...P.slice(0,2),1,rnd(N)]){
  const a=raw(v);if((a.length<=2*K)!==P.includes(v))throw Error("classifier");
  if(a.length>2*K&&!a.some(x=>evalR(x)!==evalR(x^v)))throw Error("witness");
 }
 stat.fixtures++;stat.exceptions+=E.size;
}
for(let n=6;n<=10;n++)for(let t=0;t<12;t++){
 const K=1+(n>=9?rnd(2):0),l=Math.ceil(Math.log2(2*K+1)),d=rnd(Math.min(Math.floor(n/l)-1,n-2*l)+1);
 const masks=basis(Array.from({length:n*2},()=>rnd(1<<n))).slice(0,d);if(masks.length!==d)continue;
 const R=Array.from({length:1<<n},(_,x)=>BigInt(masks.reduce((z,v,i)=>z+(sign(v&x)<<i),0)));
 const S=[...R],E=new Set();for(let t=0;t<K;t++){const x=rnd(1<<n);E.add(x);S[x]+=1000n;}
 verify(R,S,[...E],n,K);
}
const R=Array(4096).fill(0n),S=[...R],err=[0,16,32,64,128];for(const x of err)S[x]=3n;
verify(R,S,err,12,5);
console.log(JSON.stringify(stat));