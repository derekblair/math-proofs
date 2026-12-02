# A sharp law of the iterated logarithm for adapted empirical KL

Written upper and lower proofs, not Lean-verified or independently reviewed. No priority claim. Fix d≥2 and r=d−1. For adapted simplex observations X_t let S_t be their sum and A_t the sum of their predictable means. Put D_t=Σ_i S_{t,i} log(S_{t,i}/A_{t,i}), with the usual zero conventions. Then:

1. Every such adapted process satisfies limsup D_t/log log t ≤ r almost surely. More precisely for each ε>0 it eventually obeys
   D_t ≤ r log log t + (r/2+1+ε) log log log t almost surely.
2. A single infinite adapted categorical process satisfies D_t ≥ r log log t + (r/2) log log log t − O_d(1) infinitely often almost surely. In particular its limsup ratio is exactly r. This is not a succession of incompatible finite-horizon policies.
3. At each finite horizon n the maximal score M_n=max_{t≤n}D_t has the same sharp subcritical worst-case moment order as the terminal score, Θ_{d,s}((log n sqrt(log log n))^(r s)), for each fixed 0<s<1.

The two second-order coefficients differ by one; they are not asserted to be sharp. Neither the exact critical maximal moment nor the full categorical critical terminal order follows here.

## Time-uniform finite-horizon upper

For adapted categorical data, fix n and an integer shell y≥1. Use the same grid as in the [terminal categorical upper](RANDOM-BUDGET-CATEGORICAL-UPPER.md), substituting n for every grid cutoff and using actual t in the dual score
```
F_t(λ)=λ·K_t−t log(∑_i (A_{t,i}/t) exp(λ_i)).
```
The shell proof is unchanged: |finite ideal pivot-relative tilts|≤y+2+log n; the error below magnitude 1/n is at most t/(2n²); the zero-count error uses t instead of n and only gets smaller. Every shell visit at any time t≤n is therefore witnessed by one vector from a fixed set of O_d(B(y,n)^r) vectors, where B(y,n)=1+sqrt(y+1) log(en)+(y+1)log(y+2+log n).

For each fixed vector λ, the predictable likelihood ratio L_t(λ) is a mean-one nonnegative martingale and dominates exp(F_t(λ)) by Jensen. Ville's inequality bounds the probability of ever exceeding exp(y−C_d) by exp(C_d−y). There is no factor n for the possible visit times. Sum the grids over shells starting at floor(x); their growth in the shell offset is polynomial as in the terminal proof. This gives for x≥1
```
P(M_n ≥ x) ≤ C_d B(x,n)^r exp(−x).
```
See [Howard, Ramdas, McAuliffe and Sekhon](https://arxiv.org/abs/1810.08240) for the general time-uniform martingale framework. The KL reference here is the realized predictable budget, not an iid parameter.

For simplex observations, couple to the [rounded categorical process](RANDOM-BUDGET-VERTEX-ROUNDING.md). Conditional on the original F_n, the roundings have E[K_t|F_n]=S_t simultaneously at each t and exactly the original budgets at all times. The positive-part payoff (max_{t≤n}D_t−x+1)_+ is jointly convex in the concatenated t-counts for each fixed budget path. The face convention at zero budgets is valid at every time. Conditional Jensen and P(M_n≥x)≤E[(M_n−x+1)_+] transfer the categorical upper to simplex data, for x≥2, up to another constant: integrate the categorical bound from x−1 to infinity, using the polynomial growth of B. Bounded x is trivial after enlarging the constant. Integrate as in the terminal proof for the maximal subcritical MGF. The terminal lower is also a maximal lower.

For the asserted almost-sure upper let n_j=ceil(exp(exp j)). On n_{j−1}<t≤n_j, a crossing of the displayed boundary implies M_{n_j}≥r(j−1)+(r/2+1+ε)log(j−1). At this x, B(x,n_j)=O_d,ε(exp(j) sqrt(j)). Thus the probability of a crossing in block j is O_d,ε(j^(−1−ε)). First Borel–Cantelli proves eventual noncrossing. Intersect the full-measure events for a countable sequence of positive ε tending to zero.

## One infinite process attaining the leading constant

Take epochs of deterministic lengths N_j=ceil(exp(exp(j²))) and cumulative endpoints T_j. In epoch j reserve r disjoint equal phases of length ell_j=floor(N_j/r), one for each nonbaseline label, and fill any leftover rounds with baseline label 0. Each phase executes a fresh Bernoulli(1/m_j) experiment, with success its designated label and failure the baseline, m_j=ceil(ell_j^(2/3)). Check only after complete blocks of m_j trials, with B_j=floor(ell_j/m_j) blocks available. Ignore checks below b=J_j=ceil((1+T_{j−1})^4). For sufficiently large j, J_j<B_j. After the first retained normalized crossing, stop the phase experiment and fill all remaining phase rounds with baseline, still using fresh independent bits for every subsequent phase and epoch.

For the normalized crossing use the same threshold
```
u_B = sqrt(2 log log B) + log log log B/(2 sqrt(2 log log B))
```
as in the [binary finite-horizon proof](RANDOM-BUDGET-SHARP-ORDER.md). The latent unstopped block counts couple jointly to independent Poisson(1) counts with total error O(ell_j/m_j²)=o(1). [Darling–Erdős, Theorem 1](https://www.renyi.hu/~p_erdos/1956-01.pdf), applied to their centered increments, gives a lower crossing probability bounded away from zero by B_j. Removing the indices below J_j costs o(1): log log B_j=j²−log 3+o(1), log log J_j=(j−1)²+log 4+o(1), and the difference tends to infinity. Equivalently the threshold u_{B_j} minus the Darling–Erdős centering at J_j, expressed in its fluctuation units 1/sqrt(2 log log J_j), tends to infinity. Tightness of that recentered early maximum gives the claim. Hence the probability of all r retained crossings in one epoch is at least a fixed positive constant. These events are independent by the use of fresh bits and thresholds depending only on the deterministic epoch number. Second Borel–Cantelli yields infinitely many such epochs almost surely.

Suppose a designated phase crosses at block b≥J_j. At the endpoint T_j its label has count k≥b+sqrt(b)u_{B_j} and budget a≤b+T_{j−1}; other phases of the same epoch never contribute to its count or budget. Put k_0=b+sqrt(b)u_{B_j}, a_0=b+T_{j−1}. For large j, k≥k_0>a_0≥a. The scalar Poisson score g(k,a)=k log(k/a)−k+a increases with k and decreases with a in this range. Its second derivative in k is 1/k, hence
```
g(k,a) ≥ g(k_0,a_0) ≥ (k_0−a_0)²/(2 k_0)
       = (u_{B_j}−T_{j−1}/sqrt(b))² / (2(1+u_{B_j}/sqrt(b)))
       = u_{B_j}²/2−o(1).
```
The last error is uniform for b≥J_j, since u_{B_j}=O(j) and sqrt(b)≥(1+T_{j−1})². All label Poisson scores are nonnegative and sum to D_{T_j} (total count equals total predictable budget). Add the r retained contributions. Now u_{B_j}²/2=log log B_j+(1/2)log log log B_j+o(1), log log T_j=j²+o(1), so this proves the claimed infinite subsequence and matching leading constant.

## Exact finite support control for the pathwise rounding step

The following independent integer diagnostic checks Jensen for a maximal positive-part quadratic payoff over the whole count path, with each step's original predictable budget. It covers 8,064 latent paths and 631,599 rounded paths; 8,052 latent comparisons are strict. It does not validate the asymptotic extreme-value theorem.

```js
let seed=41, leaves=0, roundings=0, strict=0;
function rnd(k){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%k}
function simplex(d){let x=Array(d).fill(0);for(let j=0;j<4;j++)x[rnd(d)]++;return x}
function check(d,n){
  const z=Array(d).fill(0), q=(u,a)=>u.reduce((s,v,j)=>s+((j+1)*v-a[j])**2,0);
  function latent(t,U,A,B,s){
    if(t===n){let den=4**n,total=0,weighted=0;
      function round(t,C,w,best){
        if(t===n){total+=w;weighted+=w*best;roundings++;return}
        for(let j=0;j<d;j++)if(U[t][j]){C[j]+=4;round(t+1,C,w*U[t][j],Math.max(best,Math.max(0,q(C,A[t])-4)));C[j]-=4}
      }
      round(0,z.slice(),1,0);if(total!==den||weighted<den*s)throw Error("maximal Jensen control failed");
      leaves++;strict+=weighted>den*s;return;
    }
    let u=simplex(d),v=simplex(d),a=z.map((_,j)=>(t?A[t-1][j]:0)+u[j]+v[j]);
    for(const x of [u,v]){let b=B.map((w,j)=>w+x[j]);latent(t+1,[...U,x],[...A,a],b,Math.max(s,Math.max(0,q(b,a)-4)))}
  }
  latent(0,[],[],z,0);
}
for(let d of [2,3])for(let n=1;n<=6;n++)for(let t=0;t<32;t++)check(d,n);
console.log({leaves,roundings,strict});
```
