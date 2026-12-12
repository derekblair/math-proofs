# Mixed-radix pointwise equality-atom obstruction

For integer B≥1 let D=2^B, and for r≥1 put X=Y=[D]^r. Let T(x,y)=∏_{j=1}^r 1[x_j>y_j]. This is the conjunction of r strict additive triangle-score comparisons with a singleton third part and signed edge magnitudes below 2^B. Consider a POINTWISE exact representation T=Σ_l c_l 1[u_l(x)+v_l(y)=a_l], where each label map may be completely arbitrary (all coordinates may be coupled; allow reals with exact equality), and coefficients are real. Then
  Σ_l |c_l| ≥ [(H_{D−1}−1+1/D)/π]^r.
In particular a signed ±1 formula has at least (B ln 2/(2π))^r atoms for B≥3. Arbitrary unbounded coefficients are not excluded by this atom-count formulation: then the conclusion is total coefficient magnitude, not atom count. This is a model barrier, not a lower bound for algebraic operations, aggregate reductions, or any SAT or counting algorithm. This particular target can be aggregated without any equality expansion by orthogonal range counting. An algorithm that fixes a non-singleton third part or calls one strict triangle count instead of expanding into equalities can avoid this pointwise restriction, as the separate B-free real bucket counter demonstrates.

Proof. Let H(i,j)=1/(i−j) for i≠j, and H(i,i)=0. The bounded Fourier multiplier φ(t)=i(π−t) for 0<t<2π has Fourier coefficients φ̂(k)=1/k for k≠0 and φ̂(0)=0: integrate by parts. If a, b are finitely supported sequences, the bilinear form of convolution by these coefficients is the integral pairing of their finite trigonometric polynomials through φ. By Parseval and Cauchy its magnitude is at most π||a||₂||b||₂. Thus the finite kernel H has Euclidean operator norm ≤π. The tensor H^⊗r has norm ≤π^r, also obtained without singular value theory by using the r-variate multiplier ∏φ(t_j). Every equality atom is the disjoint union of Cartesian products A_t×B_t, with left and right label fibers separately disjoint (write labels as u and a−v). Therefore the absolute pairing against H^⊗r is bounded by the triangle inequality and norm estimate by
  π^r Σ_t sqrt(|A_t||B_t|) ≤ π^r sqrt((Σ_t |A_t|)(Σ_t |B_t|)) ≤ π^r D^r.
For the target, all surviving signs of the kernel are positive. Its pairing is the rth power of Σ_{i>j}1/(i−j)=Σ_{s=1}^{D−1}(D−s)/s=D H_{D−1}−D+1. Compare the two via linearity and absolute coefficients. The integral bound H_{D−1}≥ln D gives the stated explicit asymptotics.

Matching construction for this comparator model: 1[x>y] partitions by its highest differing bit j. For bit j, the left label is high prefix when x_j=1, else a left-only sentinel; the right label is the same high prefix when y_j=0, else a different right-only sentinel. Equality matches exactly the intended branch; no sentinels match real prefixes. There are exactly B atoms. Tensoring across r yields B^r atoms (one per tuple of highest differing bit choices), since conjunction of equality atoms can use a product label and then encode that label into a single index. All those coefficients are +1. This validates the (constant-per-coordinate) sharpness of the scale-choice count under this model with signed or arbitrarily nonlinear label maps.

Nothing here is a priority claim. The discrete Hilbert transform proof is supplied so no external theorem is needed. Standalone deterministic finite cross-check: 11 (B,r) combinations, 75,428 matrix entries, 220 BigInt exact sampled equality-fiber pairings. Exact finite kernel entries are scaled by lcm(1,...,D−1)^r; sampled norm-side check uses rational 22/7>π and does not replace analytic proof.

```javascript
(() => {
let seed=0x786412a1, rnd=m=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>12)%m;
const gcd=(a,b)=>b?gcd(b,a%b):a;
let finite=0, entries=0, normTests=0;
for(let B=1;B<=5;B++)for(let r=1;r<=3;r++){
 const D=1<<B,N=D**r;if(N>256)continue;
 let L=1n;for(let v=1;v<D;v++){let w=BigInt(v);L=L/gcd(L,w)*w;}
 const ds=Array.from({length:N},(_,z)=>Array.from({length:r},(_,j)=>(z>>(B*j))&(D-1)));
 let T=Array.from({length:N},()=>Array(N).fill(0)),K=Array.from({length:N},()=>Array(N).fill(0n));
 for(let i=0;i<N;i++)for(let j=0;j<N;j++){
   T[i][j]=+ds[i].every((x,s)=>x>ds[j][s]);
   let m=1, k=1n;
   for(let t=0;t<r;t++){
     let left=ds[i][t],right=ds[j][t];k*=left===right?0n:L/BigInt(left-right);
     let c=0;
     for(let bit=0;bit<B;bit++){
       let a=(left>>bit)&1 ? 1+(left>>(bit+1)):-1;
       let b=(right>>bit)&1 ? -2:1+(right>>(bit+1));
       c+=+(a===b);
     }
     m*=c;
   }
   if(m!==T[i][j])throw Error("dyadic upper");
   K[i][j]=k;entries++;
 }
 let val=0n;for(let i=0;i<N;i++)for(let j=0;j<N;j++)if(T[i][j])val+=K[i][j];
 let scalar=0n;for(let d=1;d<D;d++)scalar+=BigInt(D-d)*L/BigInt(d);
 if(val!==scalar**BigInt(r))throw Error("dual pairing");
 for(let z=0;z<20;z++){
   let p=1+rnd(Math.min(20,N)),A=ds.map(()=>rnd(p)),C=ds.map(()=>rnd(p));
   let a=0n;for(let i=0;i<N;i++)for(let j=0;j<N;j++)if(A[i]===C[j])a+=K[i][j];
   if(a<0n)a=-a;
   if(a*7n**BigInt(r)>22n**BigInt(r)*BigInt(N)*L**BigInt(r))throw Error("norm check");
   normTests++;
 }
 finite++;
}
return {finite,entries,normTests};
})()
```
