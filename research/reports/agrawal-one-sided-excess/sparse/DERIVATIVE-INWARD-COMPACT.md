# Both signed derivative bounds at large binomial intensity, all tilt parameters

**Status:** written proof and external exact integer replay, not Lean-verified. This completes the signed sharp derivative inequality in the range q=n min(p,1−p)≥300,000 for all 0<a≤1; it is not the unrestricted derivative conjecture and is not a Lean solution of Agrawal IV.2.

For p≤1/2 consider the inward upper sign. The [inward tilt note](DERIVATIVE-INWARD-TILT.md) covers σ=an outside [1/4,288] and p≤exp(−64). The [outward note](DERIVATIVE-OUTWARD-COMPACT.md) already covers the outward sign for q≥100,000, and reflection covers the other ordering of p. It remains to handle the compact inward window p∈[2^(-96),1/2], σ∈[1/4,288]. This overlaps the very-small-p range since log 2>2/3, by the first term of its positive atanh series.

## Uniform discrete-to-continuous comparison

Let K(r)=KL(r||p), F(z)=z exp(−z), and G(r)=F(σK(r)) for r≥p, zero otherwise. G is continuous and unimodal: on the signed range K increases and F has one maximum. At a strictly interior integer outcome k, Stirling bounds its self-mode mass by 1/sqrt(2πn r(1−r)), r=k/n. Thus the integral to compare to the scaled derivative is

    sqrt(2σ/π) ∫ₚ¹ F(σK(r)) / sqrt(r(1−r)) dr.

For the lattice bound, split at r=1/2 and parameterize the respective halves by y=2r and y=2(1−r), each y∈[0,1]. On each half the discrete envelope is sqrt(σ/π) times the right Riemann sum of y^(-1/2) G(r(y)) h(y) with spacing 2/n, where h(y)=(1−y/2)^(-1/2). If n is even, counting the midpoint twice is harmless for an upper bound. The last fractional cell, when present, belongs to the integral but not the sum. The mass of y^(-1/2) on any cell of length 2/n is at most 2sqrt(2/n) and at least the cell length times its right endpoint weight. As in the outward argument, the excess of the right sum over the integral is at most this maximum cell mass times the positive variation of G times h. The positive variation of that product is at most (2sqrt(2)−1)/e, since G is unimodal in either traversal and h increases from 1 to sqrt(2). The zero endpoint is outside the signed range, and the all-success atom contributes at most 2sqrt(σ/n)/e.

Consequently the total scaled error from both meshes and the atom is at most

    [4sqrt(2/π)(2sqrt(2)−1)+2]/e · sqrt(σ/n)
      < (13/4) sqrt(σ/n) < 0.072,

using sqrt(2/π)<5/6, sqrt(2)<3/2, e>8/3, n≥2q≥600,000 and σ≤288. The last comparison squares to a rational inequality.

## Compact interval cover

For the integral, move the mean together with p: write r=p+(1−p)c. Then D_p(c)=KL(r||p) increases in c∈[0,1] and decreases in p at fixed c. For the latter, the binary channel that flips a zero to one with probability (p₂−p₁)/(1−p₁), leaving ones unchanged, sends both distributions at p₁ to their counterparts at p₂. Apply the relative-entropy log-sum inequality to that channel. Equivalently this is joint convexity after both distributions are mixed with the point mass at one.

Use c=u²/2 on [0,1/2] and c=1−u²/2 on [1/2,1]. With the common outside factor 2sqrt(σ/π), the integrands are F(σD_p(c)) times these respective weights on u∈[0,1]:

    w_lower = u sqrt((1−p)/(2r(1−c))),
    w_upper = sqrt((1−p)/r).

Both weights increase in u and decrease in p. For the lower weight, u²/r grows with u and 1/(1−c) grows too; the upper weight follows from r decreasing with u. Thus the upper endpoint in u and lower endpoint in p give upper weights. Monotonicity of D in c and p, and unimodality of F, provide the upper F on each interval.

The exact cover below uses 760 p blocks, 162 σ blocks, and 128 u cells per half. Each log is enclosed by 16 atanh terms at scale 2^40 with dyadic range reduction, an exact tail check, and directed rounding. The exponential grid is a directed upper recurrence using 1−1/1024+(1/1024)^2/2; F decreases beyond 1, so values past 32 need only the bound at 32. Weight square roots are enclosed by integer square roots plus one fixed-point unit. Each weighted upper sum is compared after squaring, using π>157/50. The exact bound is 33/50 for every box, so the total scaled derivative is <0.732<2/e throughout the window. The floating-point maximum printed by the replay is only a diagnostic.

```javascript
console.log((() => {
const S=1n<<40n,N=128n,C=2n*N*N,B=1024n;
const fl=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b), ce=(a,b)=>-fl(-a,b);
function log12(P,Q){if(P<Q||P>2n*Q)throw 'log range';let A=P-Q,C=P+Q,an=A,cn=C,t=0n;
 for(let j=0n;j<16n;j++){t+=2n*S*an/((2n*j+1n)*cn);an*=A*A;cn*=C*C;}
 if(18n*S*an>=264n*cn)throw 'remainder';return[t,t+17n];}
const L2=log12(2n,1n);
function logI(P,Q){let s=0n;while(P<Q){P*=2n;s--;}while(P>2n*Q){Q*=2n;s++;}
 const [l,u]=log12(P,Q);return s>=0n?[l+s*L2[0],u+s*L2[1]]:[l+s*L2[1],u+s*L2[0]];}
function sqrt(x){if(x<=1n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let z=(y+x/y)/2n;if(z>=y)return y;y=z;}}
const p=[];for(let k=96n;k>=2n;k--)for(let j=0n;j<8n;j++)p.push([8n+j,8n*(1n<<k)]);p.push([1n,2n]);
const sig=[];for(let k=-2n;k<=7n;k++)for(let j=0n;j<16n;j++)
 sig.push(k<0n?[16n+j,16n*(1n<<(-k))]:[(16n+j)*(1n<<k),16n]);
sig.push([256n,1n],[272n,1n],[288n,1n]);
const cs=[...new Set(Array.from({length:Number(N)+1},(_,i)=>{const k=BigInt(i);return[k*k,C-k*k];}).flat())];
const logOther=new Map(cs.map(c=>[c,c===C?[0n,0n]:logI(C-c,C)]));
function d(p,c){const [P,D]=p;const R=P*C+(D-P)*c,T=D*C;
 if(c===0n)return [0n,0n];
 const [l,u]=logI(R,P*C),[v,w]=logOther.get(c);
 let a=fl(R*l+(T-R)*v,T), b=ce(R*u+(T-R)*w,T);
 return[a<0n?0n:a,b];}
const E=ce(S*(2n*B*B-2n*B+1n),2n*B*B),FT=[];let x=S;
for(let j=0n;j<=32n*B;j++){FT.push(ce(j*x,B));x=ce(x*E,S);}
const peak=ce(1000n*S,2718n);
let max=0,arg=null,checks=0;let first=new Map(cs.map(c=>[c,d(p[0],c)]));
for(let i=0;i<p.length-1;i++){
 const next=new Map(cs.map(c=>[c,d(p[i+1],c)]));const [P,D]=p[i];const row=[];
 for(let k=0n;k<N;k++){const l=k*k,h=(k+1n)*(k+1n);
  let num=(D-P)*h*C,den=(P*C+(D-P)*h)*(C-h);
  row.push([next.get(l)[0],first.get(h)[1],sqrt(S*S*num/den)+1n]);
  num=(D-P)*C;den=P*C+(D-P)*(C-h);
  row.push([next.get(C-h)[0],first.get(C-l)[1],sqrt(S*S*num/den)+1n]);}
 for(let j=0;j<sig.length-1;j++){let sum=0n;const [a,b]=sig[j],[c,d]=sig[j+1];
  for(const [l,h,w] of row){const L=fl(a*l,b),H=ce(c*h,d);
   const f=L>=32n*S?FT[Number(32n*B)]:L>=S?FT[Number(fl(L*B,S))]:H<=S?FT[Number(ce(H*B,S))]:peak;
   sum+=ce(f*w,S);
  }
  if(200n*c*sum*sum*10000n>=157n*d*N*N*S*S*4356n)throw 'failed '+i+' '+j;
  let ap=2*Math.sqrt(Number(c)/Number(d)/3.14)*Number(sum)/(Number(N)*Number(S));
  if(ap>max){max=ap;arg=[i,j];}checks++;
 }
 first=next;
}
return {checks,max,arg};
})());
```
