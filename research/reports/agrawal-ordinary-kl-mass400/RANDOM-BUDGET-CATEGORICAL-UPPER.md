# Sharp subcritical order for adapted categorical KL

Written proof, not Lean-verified or independently reviewed; no priority claim. For n adapted categorical trials with d fixed labels, random realized budget A and count vector K, let D=∑ K_i log(K_i/A_i) and G_{n,d}(s)=sup E exp(sD). For fixed d≥2 and 0<s<1, the upper below matches [the common-baseline lower bound](RANDOM-BUDGET-CATEGORICAL-LOWER.md):
```
G_{n,d}(s) = Θ_{d,s}((log n)^((d−1)s) (log log n)^((d−1)s/2)).
```
This does not settle the critical s=1 upper for d>2.

## 1. Dual score and the pivot

For any fixed vector λ, the predictable joint likelihood-ratio martingale has terminal value exp(λ·K)/∏_t ∑_i p_{ti} exp(λ_i) and expectation 1. By Jensen it is at least exp(F(λ)), where
```
F(λ)=λ·K−n log(∑_i (A_i/n) exp(λ_i)).
```
Coordinates with A_i=0 have K_i=0 almost surely. On an integer shell y≤D<y+1 (y≥1), take a pivot p of maximal empirical count k_p≥n/d. For positive counts let ρ=k_p/A_p and choose the ideal tilts λ_i=log(k_i/A_i)−log ρ, so λ_p=0. For a zero count the ideal tilt is minus infinity; such coordinates can instead take a common finite negative grid value. For any k_i≥1, the nonnegative Poisson score g_i=k_i log(k_i/A_i)−k_i+A_i is at most D since the g_i sum to D. Hence
```
−log n ≤ log(k_i/A_i) ≤ y+2.
```
All finite ideal pivot-relative tilts lie in [−L_y,L_y] with L_y=y+2+log n.

## 2. Charge rounding error in terms of D, not n

At coordinate i≠p with k_i>0, group labels i,p and apply the two-cell chain rule for KL. The within-pair term alone gives
```
D ≥ (k_i+k_p) [log(1−v+v exp(−λ_i)) + v λ_i],
v=k_i/(k_i+k_p).
```
The bracket as a function of −λ_i is a centered Bernoulli log-MGF. On tilts of absolute value at most 1 its second derivative is at least e^-1 v(1−v) (its logarithmic derivative has absolute value ≤1). By convexity, beyond 1 its value is at least linear times the corresponding value at ±1. Since k_p/(k_i+k_p)≥1/d, this proves
```
k_i min(λ_i²,|λ_i|) ≤ 2 e d D.
```

For each nonpivot positive count round λ_i *down* on the following fixed shell grids, including both signs:
- On magnitudes from 1/n to 1, geometric ratio 1+1/sqrt(y+1).
- On magnitudes from 1 to L_y, geometric ratio 1+1/(y+1).
- Include 0, ±1/n, ±1, and the necessary next negative grid point at interval ends, or clip that point to the included endpoint. The pivot is not gridded.

Writing δ_i=rounded tilt minus ideal tilt, δ_i≤0. It obeys |δ_i|≤1/n below magnitude 1/n, |δ_i|≤|λ_i|/sqrt(y+1) in the middle band, and |δ_i|≤|λ_i|/(y+1) in the large band. Negative tilts are rounded toward larger magnitude, positive toward smaller. For zero counts take rounded tilt −L_y.

Set q_i=k_i/n. The loss in dual score is
```
D−F(rounded) =
 n log(∑_{k_i>0} q_i exp(δ_i) + ρ ∑_{k_i=0}(A_i/n) exp(−L_y))
 − ∑_{k_i>0} k_i δ_i.
```
The logarithm is at most its argument minus 1. Zero-count terms cost at most nρ exp(−L_y)≤1. For negative δ, exp(δ)−1−δ≤min(δ²/2,|δ|). Small magnitudes therefore cost at most 1/(2n) in aggregate. Each remaining coordinate costs at most 2 e d D/(y+1)≤2 e d by the within-pair estimate. Thus the rounded vector has F≥D−C_d. The argument is pathwise; the finite family in the next step is fixed before looking at the outcome.

## 3. Count grids and integrate

There are d pivot choices and at most O(B(y)^(d−1)) vectors per pivot on shell y, where
```
B(y)=1+sqrt(y+1) log(en)+(y+1) log(y+2+log n).
```
Each has E exp(F)≤1, so Markov and the union bound give P(y≤D<y+1)≤C_d B(y)^(d−1) exp(−y). Summing from floor(x) bounds P(D≥x) for x≥1 by C′_d B(x)^(d−1) exp(−x): B(floor(x)+j)≤C(1+j)^2 B(x) and the resulting polynomial-geometric series converges.

With L=log(en), U=log(eL), and r=d−1, put x_0=r log(L sqrt U). For sufficiently large n, x_0≥1. The elementary bounds x_0≤C_d U and B(x_0+t)/(L sqrt U)≤C_d(1+t)^2 give after the cutoff a tail at most C_d(1+t)^(2r) exp(−t). Integrate against s exp(sx), using the trivial tail bound 1 below x_0. The integral is finite for s<1 and gives the asserted upper with (L sqrt U)^(rs).

Diagnostic only: a 3,200-instance floating check across d=2,3,5,9 and n=7,31,256,2048 included rare budgets and zero observed cells, and confirmed the one-sided loss domination by the per-coordinate error charges. It is not part of the proof. For related context see [Agrawal's iid fixed-reference result](https://arxiv.org/abs/1904.02291) and [time-uniform likelihood-ratio concentration](https://arxiv.org/abs/1810.08240); the reference vector here is the realized predictable budget.
