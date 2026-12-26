"use strict";
// Usage: node agrawal-two-sided-derivative-audit-2026-12-01.js [first n] [last n]
// Exact dyadic-box checker. The n=2 corner and the two excluded parameter tails are analytic.
const T=1n<<48n,S=1<<18,SB=BigInt(S),AD=1<<17,H=AD*S,G=H/1024,B=1024n;
const fl=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),ce=(a,b)=>-fl(-a,b);
function srt(x){if(x<=1n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let z=(y+x/y)/2n;if(z>=y)return y;y=z;}}
function l12(P,Q){
 if(P<Q||P>2n*Q)throw 'log range';let a=P-Q,c=P+Q,an=a,cn=c,s=0n;
 for(let i=0n;i<16n;i++){s+=2n*T*an/((2n*i+1n)*cn);an*=a*a;cn*=c*c;}
 if(18n*T*an>=264n*cn)throw 'log tail';
 return [s,s+17n];
}
const L2=l12(2n,1n);
function log(P,Q){let j=0n;while(P>2n*Q){Q*=2n;j++;}const [a,b]=l12(P,Q);return [a+j*L2[0],b+j*L2[1]];}
const p=[];for(let j=-60n;j< -8n;j+=2n)p.push([1n,1n<<(-j)]);
for(let j=-8n;j< -1n;j++)for(let i=0n;i<8n;i++)p.push([8n+i,8n*(1n<<(-j))]);
p.push([1n,2n]);
const a=[];for(let j=-14;j<0;j++)for(let k=0;k<8;k++)a.push((8+k)*2**(j+14));a.push(AD);
const E=ce(T*(2n*B*B-2n*B+1n),2n*B*B),ft=[];let e=T;
for(let j=0n;j<=32n*B;j++){ft.push(Number(ce(j*e*SB,B*T)));e=ce(e*E,T);}
const peak=Number(ce(1000n*SB,2718n)),flat=ft[32768];
const powers=Array.from({length:1024},(_,i)=> {const k=BigInt(i);return k**k;});
function prepare(n){
 const N=BigInt(n),mass=[S],entropy=[[0n,0n]];let c=1n;
 for(let k=1n;k<=N;k++){const j=N-k;c=c*(j+1n)/k;
  mass.push(Number(ce(c*powers[Number(k)]*powers[Number(j)]*SB,powers[n])));
  const [a,b]=log(N,k), [u,v]=j===0n?[0n,0n]:log(N,j);
  entropy.push([-k*b-j*v,-k*a-j*u]);
 }return [mass,entropy];
}


const a2=[...new Set([...a,7*AD/8])].sort((l,r)=>l-r);
const cachedLog=new Map(),cachedRoot=new Map();
function rootBound(w){let x=cachedRoot.get(w);if(x===undefined){x=Number(srt(4n*SB*SB*BigInt(w)/BigInt(AD))+1n);cachedRoot.set(w,x);}return x;}
function logAt(P,Q){const id=P+'/'+Q;let l=cachedLog.get(id);if(!l){l=[log(Q,P),log(Q,Q-P)];cachedLog.set(id,l);}return l;}
function midpoint(l,r){const d=l[1]>r[1]?l[1]:r[1];let m=l[0]*(d/l[1])+r[0]*(d/r[1]),D=2n*d;while(m%2n===0n){m/=2n;D/=2n;}return [m,D];}
function run(loN,hiN){
 const stats={loN,hiN,leaves:0,splits:0,skip:0,max:0,deep:0,arg:[]};
 for(let n=loN;n<=hiN;n++){
  const N=BigInt(n), [mass,entropy]=prepare(n), cache=new Map();
  function row([P,Q]){
    const id=P+'/'+Q;let R=cache.get(id);if(R)return R;
    const [[l,u],[v,w]]=logAt(P,Q),low=[],high=[];
    for(let k=0;k<=n;k++){let i=BigInt(k),j=N-i,[L,U]=entropy[k];low.push(Number(fl((L+i*l+j*v)*SB,T)));high.push(Number(ce((U+i*u+j*w)*SB,T)));}
    R={P,Q,low,high,ceilMean:Number(ce(N*P,Q)),floorMean:Number(fl(N*P,Q))};cache.set(id,R);return R;
  }
  function check(L,R,v,w,d){
   if(n===2&&16n*L.P>=7n*L.Q&&8*v>=7*AD){stats.skip++;return;}
   let s=0;
   for(let k=0;k<=n;k++){
    const low=k<L.ceilMean ? L.low[k] : k>R.floorMean ? R.low[k] : 0;
    const lo=v*Math.max(0,low),hi=w*Math.max(L.high[k],R.high[k]);
    const f=lo>=H?ft[Math.min(32768,Math.floor(lo/G))]:hi<=H?ft[Math.ceil(hi/G)]:peak;
    s+=Math.ceil(f*mass[k]/S);
   }
   const out=rootBound(w);
   const bound=Math.ceil(out*s/S);
   if(1000*bound<1386*S){stats.leaves++;if(bound>stats.max){stats.max=bound;stats.arg=[n,String(L.P)+'/'+L.Q,v,w];}stats.deep=Math.max(stats.deep,d);return;}
   if(d>=18)throw Error(JSON.stringify([n,String(L.P)+'/'+L.Q,v,w,bound/S]));
   stats.splits++;
   if(d%3!==2||w-v<=1){const M=row(midpoint([L.P,L.Q],[R.P,R.Q]));check(L,M,v,w,d+1);check(M,R,v,w,d+1);}
   else {const m=(v+w)>>1;check(L,R,v,m,d+1);check(L,R,m,w,d+1);}
  }
  for(let j=0;j+1<p.length;j++){const L=row(p[j]),R=row(p[j+1]);for(let i=0;i+1<a2.length;i++)if(a2[i+1]*16*n>=AD)check(L,R,a2[i],a2[i+1],0);}
 }
 stats.max/=S;return stats;
}

const first = Number(process.argv[2] ?? 2);
const last = Number(process.argv[3] ?? 256);
if (!Number.isInteger(first) || !Number.isInteger(last) || first < 2 || first > last || last > 1023) throw new Error("require 2 <= first <= last <= 1023");
console.log(JSON.stringify(run(first,last)));
