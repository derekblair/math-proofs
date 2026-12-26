# Sharp signed binomial KL derivative bound: full external proof

**Status: complete written computer-assisted proof, not end-to-end Lean-verified.** No priority claim. The exact statement proved below is the sharp-constant question left open in Section X of [Sungwoo Kang's November 30 preprint](https://doi.org/10.5281/zenodo.24668945). Kang's paper proves [Agrawal's IV.2](https://arxiv.org/html/1904.02291) and gives derivative cap 0.99. This result is about the stronger optimal cap 2/e, not a first proof of IV.2.

## Statement and consequences

Let X~Bin(n,p) and D(k)=n KL(k/n||p). Let M_+(s) be the moment generating function with statistic D(X) on X>np and zero otherwise, and M_− its reflected analogue. For every positive integer n, p∈[0,1], and a∈(0,1],

    2 a^(3/2) M_±'(1−a) ≤ 2/e.

Consequently, the coefficient 2/e gives

    M_±(s) ≤ 1 + (2/e)((1−s)^(-1/2)−1),     0≤s<1.

This follows by integrating the derivative bound from s=0; M_±(0)=1. The coefficient cannot be lowered: already at n=1,p=e^(-1) the upper derivative at zero is 1/e, and the derivative at zero of (1−s)^(-1/2)−1 is 1/2. In fact every n attains equality for the derivative at a=1 with p=e^(-1/n): then np>n−1 (by exp(−x)>1−x), only X=n can contribute, with probability e^(-1) and D(n)=1. Degenerate p=0,1 have statistic zero almost surely.

For the two-sided binomial statistic, add the two one-sided excesses, obtaining 1+(4/e)((1−s)^(-1/2)−1). Agrawal's Proposition II.2 then raises this bound to the power k−1 for a multinomial alphabet of size k. Sharpness is claimed **only** for the one-sided constant; the sum of the two individual bounds need not be sharp.

## Coverage and remaining finite census

Reflection reduces the upper derivative to outward p≥1/2 and inward p≤1/2. The [unrestricted outward proof](DERIVATIVE-OUTWARD-UNIVERSAL.md) covers the former. The [n≥1024 proof](DERIVATIVE-N1024-REDUCTION.md) handles all larger orders. The same upper bound for n=1 is immediate from the single contributing atom: with F(z)=z exp(−z), the scaled summand is 2sqrt(a) F(aD(1))≤2/e. The [uniform compactification](DERIVATIVE-FINITE-ORDER-REDUCTION.md) covers q=np≤exp(−34) and an≤1/16 at every order. For 2≤n≤1023, p≤2^(-60) implies q≤2^(-50)<exp(−34), so it remains to verify the closed domains

    n=2,…,1023,   p∈[2^(-60),1/2],   a∈[1/(16n),1].

For p in [P,Q], include every k≥ceil(nP), allowing extra nonnegative terms. The genuinely eligible term has D(k) between D(k;Q) and D(k;P), with the lower bound zero if k<nQ. This follows directly from ∂D/∂p=(np−k)/(p(1−p)) on the signed range. The probability at the fitted mean r=k/n is the exact rational binomial mass m_k = binom(n,k) k^k (n−k)^(n−k)/n^n (0^0=1 for this formula). The change of measure `P_p(X=k)=m_k exp(−D(k))` gives the scaled summand `2sqrt(a) m_k F(aD(k))`. Using the unimodality of F encloses the entire box. If a lower score reaches 32, its exact score and all subsequent eligible scores remain at least 32 because D increases with k above np. Each remaining mass is at most one and F is decreasing, so the universal grid bound at 32 bounds each remaining summand before the outside scale.

The replay uses a dyadic coarse grid and adaptive bisection on any cell not yet below 0.735. Exact p midpoints and a midpoints overlap at their edges and a monotone cutoff chooses the first a cell at or below 1/(16n). No floating screening decides coverage. Atanh logarithm bounds (16 terms; dyadic reduction and exactly checked geometric tail) and the exponential grid recurrence are the same as in the preceding certificates. Every threshold decision is exact fixed-point arithmetic. Number values used by the inner loop are exact integers: D<60n<2^16 with ample room for the log enclosure; the directed endpoint multipliers are at most 2^17 over scores at scale 2^18, so these products are <2^51. F/mass products are at most 2^36. Sum times the outside sqrt upper bound is below 2^48. All rounding divisions are powers of two. Since e<2.72, the accepted cap 0.735 is strictly below 2/e. This certificate has no equality boxes; the analytic and outward proofs handle equality.

## Verified replay counts

| n range | Initial boxes | Accepted leaves | Splits | Max depth |
|---|---:|---:|---:|---:|
| 2–2 | 3362 | 3362 | 0 | 0 |
| 3–128 | 809586 | 809632 | 46 | 1 |
| 129–256 | 980638 | 987395 | 6757 | 1 |
| 257–384 | 1044926 | 1059729 | 14803 | 1 |
| 385–512 | 1083794 | 1107221 | 23427 | 2 |
| 513–640 | 1115118 | 1151900 | 36782 | 2 |
| 641–768 | 1142588 | 1192721 | 50133 | 2 |
| 769–896 | 1160874 | 1219048 | 58174 | 2 |
| 897–1023 | 1165220 | 1229666 | 64446 | 2 |
| Total | 8506106 | 8760674 | 254568 | 2 |

Run the following with Node.js (a current V8-compatible JavaScript runtime). Each line reports a separate complete order interval. To replay one shard, run the same enclosed `run(first,last)` only on that interval. The printed decimal maximum is diagnostic; the pass condition `1000*tot < 735*S` compares exact integer numerators. The table was reproduced by executing all shards, with no uncovered orders or parameter boxes.

```javascript
const run = (() => {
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
const logs=p.map(([P,D])=>[log(D,P),log(D,D-P)]);
const a=[];for(let j=-14;j<0;j++)for(let k=0;k<8;k++)a.push((8+k)*2**(j+14));a.push(AD);
const root=a.map(v=>Number(srt(4n*SB*SB*BigInt(v)/BigInt(AD))+1n));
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
function scores(n,H,j,pair,lp){
 const N=BigInt(n),[P,D]=pair??p[j],[[a,b],[u,v]]=lp??logs[j],K=Number(ce(N*P,D));
 const lo=new Float64Array(n+1),hi=new Float64Array(n+1);
 for(let k=K;k<=n;k++){
   const i=BigInt(k),l=N-i,[L,U]=H[k];
   const x=fl((L+i*a+l*u)*SB,T),y=ce((U+i*b+l*v)*SB,T);
   lo[k]=Number(x<0n?0n:x);hi[k]=Number(y);
 }
 return [K,lo,hi];
}
const roots=new Map(a.map((x,i)=>[x,root[i]]));
function rt(w){let s=roots.get(w);if(s!==undefined)return s;s=Number(srt(4n*SB*SB*BigInt(w)/BigInt(AD))+1n);roots.set(w,s);return s;}
function run(first,last){let boxes=0,max=0,arg=[],splits=0,base=0,deep=0;
for(let n=first;n<=last;n++){
 const [mass,E]=prepare(n),A=a.findIndex(u=>u*16*n>=AD)-1;
 let prev=scores(n,E,0), splitCache=new Map();
 function mid(l,r){
   const d=l[1]>r[1]?l[1]:r[1];let m=l[0]*(d/l[1])+r[0]*(d/r[1]),D=2n*d;
   while((m&1n)===0n){m/=2n;D/=2n;}
   const id=m.toString()+'/'+D.toString();
   let b=splitCache.get(id);
   if(b===undefined){b=[m,D,scores(n,E,0,[m,D],[log(D,m),log(D,D-m)])];splitCache.set(id,b);}
   return b;
 }
 function check(LR,HR,v,w,j,i,depth) {
   const [K,_,hi]=LR[2],[K2,low]=HR[2];let sum=0;
   for(let k=K;k<=n;k++){
     const L=k<K2?0:v*low[k],U=w*hi[k];let f;
     if(L>=32*H){sum+=(n-k+1)*flat;break;}
     if(L>=H)f=ft[Math.floor(L/G)];
     else if(U<=H)f=ft[Math.ceil(U/G)];
     else f=peak;
     sum+=Math.ceil(f*mass[k]/S);
   }
   const tot=Math.ceil(rt(w)*sum/S);
   if(1000*tot<735*S){
     if(tot>max){max=tot;arg=[n,j,i,depth];}boxes++;if(depth>deep)deep=depth;return;
   }
   if(depth>=24)throw Error('unclosed '+[n,j,i,tot/S]);
   splits++;
   const m=(v+w)>>1;
   if(depth%3!==2||m===v){const z=mid(LR,HR);check(LR,z,v,w,j,i,depth+1);check(z,HR,v,w,j,i,depth+1);}
   else{check(LR,HR,v,m,j,i,depth+1);check(LR,HR,m,w,j,i,depth+1);}
 }
 for(let j=0;j+1<p.length;j++){
    const row=scores(n,E,j+1),L=[...p[j],prev],R=[...p[j+1],row];splitCache.clear();
    for(let i=Math.max(0,A);i+1<a.length;i++){base++;check(L,R,a[i],a[i+1],j,i,0);}
    prev=row;
 }
}
if(base+splits!==boxes)throw Error("bad cover count");
return {first,last,base,boxes,splits,deep,max:max/S,arg};}
return run;
})();
for (const [first, last] of [[2,2],[3,128],[129,256],[257,384],[385,512],[513,640],[641,768],[769,896],[897,1023]]) console.log(run(first, last));
```

## Verification boundary

The analytic decomposition and exact external certificates now cover every parameter. This is a reproducible computer-assisted result, **not yet a Lean proof**. The repository’s earlier partial Lean declarations and other proofs of Agrawal IV.2 are separate from an end-to-end kernel certificate for the sharp bound. No work is counted as Lean-complete here.
