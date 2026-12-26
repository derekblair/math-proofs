# Uniform outward-tail derivative cap at large intensity, including arbitrarily small tilt

**Status:** written analytic reduction and exact integer interval replay, not Lean-verified. This strengthens the range in [the outward-tilt note](DERIVATIVE-OUTWARD-TILT.md). It does not resolve the full derivative conjecture or certify Agrawal IV.2 in Lean.

For the upper signed binomial moment and 1/2≤p<1, put q=n(1−p). For **every q≥100,000 and every 0<a≤1**, the scaled derivative satisfies 2a^(3/2) M'(1−a) ≤ 2/e. Reflection covers the lower sign for 0<p≤1/2. The previous proof covers τ=aq outside [1/2,60]; below is the compact middle. The finite-n remainder is uniform, including the all-success atom.

Write ρ=q/n, y=k/q, where k denotes the number of failures. Then D(k)=q dρ(y), with

    dρ(y) = y log y + (1/ρ−y) log((1−ρ y)/(1−ρ)),
    d0(y) = 1−y+y log y.

These are continuous at y=0 and ρ=0. On 0<y≤1, dρ(1)=dρ'(1)=0 and dρ''(y)=1/[y(1−ρ y)]. Therefore dρ decreases in y and increases in ρ, by integrating the second derivative twice. Define g(y)=F(τ dρ(y)), F(z)=z exp(−z), and h(y)=(1−ρ y)^(-1/2). Self-mode Stirling gives the strictly interior terms an upper bound

    sqrt(2τ/π) · (1/q) ∑_{k=1}^{floor(q)} (k/q)^(-1/2) g(k/q) h(k/q).

The endpoint k=0 contributes at most 2 sqrt(τ/q)/e. On each [(k−1)/q,k/q], the integral of y^(-1/2) is at least (1/q)(k/q)^(-1/2), and at most 2/sqrt(q). Comparing g(k/q)h(k/q) to all values on its cell thus bounds the displayed sum by the corresponding integral plus 2/sqrt(q) times the positive variation of gh, before the prefactor. Leftover fractional cells may be included in the integral because the integrand is nonnegative. Positive variation of g is at most 1/e (there is at most one maximum, since dρ decreases and F has only one maximum), and h increases from 1 to at most sqrt(2). The positive variation product bound gives Var⁺(gh) ≤ (2sqrt(2)−1)/e. Combining the endpoint and mesh errors and using π>3, sqrt(2)<3/2 and e>8/3 bounds their scaled sum by 2 sqrt(τ/q) ≤ 2 sqrt(60/100000) < 1/20.

Substituting y=u² in the integral, the remaining quantity is

    2 sqrt(2τ/π) ∫₀¹ F(τ dρ(u²)) h(u²) du.

The certificate below bounds it strictly by 17/25, hence the complete scaled derivative is below 73/100 < 2/e on this window. The computation checks a closed mesh of 16 ρ blocks and 238 τ blocks; each is bounded by a sum of 256 upper rectangles in u. This is not an unquantified limiting or numerical integration argument.

## Exact certificate

The fixed-point scale is 2^40. Each log interval uses the first 16 terms of the positive atanh series after dyadic reduction to a ratio in [1,2]; the explicit geometric tail is below one unit. All floors and ceilings are directed. For the exponential grid, e^(−1/1024) is bounded above by 1−1/1024+(1/1024)^2/2, and each recurrence multiplication rounds up. F increases to 1 then decreases: on each interval use the endpoint rounded away from the interval (toward the mode), or the global cap 1/e when the interval includes the mode. The sqrt used for h is exact integer floor sqrt; adding one yields an upper bound. The irrational outside sqrt disappears under squaring, with π>157/50. The last Number calculation reports an approximate max only; it does not participate in any certificate branch outcome except selecting the printed diagnostic.

Run with Node.js. Expected: 3,808 boxes pass, and the diagnostic max is about 0.675783.

```javascript
console.log((() => {
const S=1n<<40n,N=256n,N2=N*N,B=1024n;
function fl(a,b){return a>=0n?a/b:-((-a+b-1n)/b)}
function ce(a,b){return -fl(-a,b)}
function logI(P,Q){if(P<Q||P>2n*Q)throw 'range';
 let A=P-Q,C=P+Q,an=A,cn=C,t=0n;
 for(let j=0n;j<16n;j++){t+=2n*S*an/((2n*j+1n)*cn);an*=A*A;cn*=C*C;}
 if(18n*S*an>=264n*cn)throw 'remainder';
 return [t,t+17n];
}
function sqrt(x){if(x<=1n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let z=(y+x/y)/2n;if(z>=y)return y;y=z;}}
const l2=logI(2n,1n),d=[],h=[];
for(let j=0n;j<=16n;j++){let dr=[],hr=[];for(let k=0n;k<=N;k++){
  let A=k*k,p0=0n,p1=0n;
  if(k){let v=k,s=0n;while(v<N){v*=2n;s++;}
    let [l,u]=logI(v,N);
    p0=fl(2n*A*(l-s*l2[1]),N2); p1=ce(2n*A*(u-s*l2[0]),N2);}
  if(j===0n){p0+=S*(N2-A)/N2;p1+=S*(N2-A)/N2;}
  else{let P=32n*N2-j*A,Q=(32n-j)*N2;let [l,u]=logI(P,Q);p0+=fl(P*l,j*N2);p1+=ce(P*u,j*N2);}
  dr.push([p0<0n?0n:p0,p1]);const P=32n*N2;hr.push(sqrt((S*S*P)/(P-j*A))+1n);
}d.push(dr);h.push(hr);}
const eS=ce(S*(2n*B*B-2n*B+1n),2n*B*B),F=[];let m=S;
for(let i=0n;i<=100000n;i++){F.push(ce(i*m,B));m=ce(m*eS,S);}
const peak=ce(1000n*S,2718n);
let max=0, arg=null,checks=0;
for(let j=0;j<16;j++)for(let l=2n;l<240n;l++){
 let sum=0n;
 for(let k=0;k<256;k++){let a=fl(l*d[j][k+1][0],4n),b=ce((l+1n)*d[j+1][k][1],4n);
   let f=a>=S?F[Number(fl(a*B,S))]:b<=S?F[Number(ce(b*B,S))]:peak;
   if(f===undefined)throw 'table range';
   sum+=ce(f*h[j+1][k+1],S);
 }
 // (2 sqrt(2 tau/pi) sum/(N S))^2 < (17/25)^2, pi>157/50.
 let lft=100n*(l+1n)*sum*sum*625n;
 let rgt=157n*N*N*S*S*289n;
 if(lft>=rgt)throw 'failed cell '+j+' '+l;
 const approx=2*Math.sqrt(2*(Number(l)+1)/4/3.14)*Number(sum)/(Number(N)*Number(S));
 if(approx>max){max=approx;arg=[j,Number(l)];}
 checks++;
}
return {checks,max,arg};
})());
```
