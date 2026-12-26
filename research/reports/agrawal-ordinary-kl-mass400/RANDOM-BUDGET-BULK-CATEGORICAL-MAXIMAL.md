# Exact hindsight KL moments in any fixed dimension at nondegenerate budgets

Written proof, not Lean-verified or independently reviewed; no priority claim. Fix d≥2, r=d−1 and 0<ε≤1/d. For adapted simplex observations let M_bulk be the largest realized-budget KL score D_t among t≤n at which every budget fraction is at least ε, with zero included. Put T=(1−s)^−1, L=log(en), U=log(eL), and x_b=log(L U^(r/2)). Uniformly over 0≤s≤1 the worst E exp(s M_bulk) is
```
Θ_(d,ε)(T (L U^(r/2))^s)               for 1≤T≤x_b,
Θ_(d,ε)(T^(r/2+1) log(en/T))           for x_b≤T≤n,
Θ_(d,ε)(n^(r/2+1))                     for T≥n, including s=1.
```
The lower is attained up to constants by iid uniform categorical draws, without adaptive probabilities and with all times eligible. The first regime contains only **one** power of log n inside its moment scale, whereas unrestricted adaptive budgets permit (log n)^r there. This extends the [bulk binary result](RANDOM-BUDGET-BULK-MAXIMAL-CROSSOVER.md), not the unrestricted mixed-budget critical results.

## Adaptive upper: polar rather than coordinatewise logarithmic loss

Work with categorical increments, and condition on a shell y≤D_t<y+1 at an eligible time, y an integer ≥1. Use a largest empirical count as pivot, whose ideal relative logit is zero. The dual F_t(λ) is λ·K_t−t log(Σ_i A_i exp(λ_i)/t), with pivot coordinate omitted. For each fixed λ the predictable likelihood-ratio martingale dominates exp(F_t) pathwise at every t. See the [prior categorical proof](RANDOM-BUDGET-CATEGORICAL-UPPER.md) for the normalization.

When every ideal nonpivot logit has magnitude at most one, all counts are positive and the Hessian of −F_t along the segment from 0 to the optimum λ* is bounded above by t times the identity and below by c_(d,ε)t times the identity. Indeed the softmax cell probabilities are uniformly bounded below on this segment; the variance of a vector with pivot coordinate zero is at least q_p Σ_{i≠p} q_i v_i² by the pairwise variance identity. Since F_t(0)=0 and the optimum has zero gradient,
```
c_(d,ε) t ||λ*||² ≤ D_t ≤ C_d t ||λ*||².
```
Cover the sphere in r dimensions with an angular mesh O(1/sqrt(y+1)) and size O_d((y+1)^((r−1)/2)), e.g. elementary sphere charts with one largest coordinate. Cover the radius from c_d sqrt(y/n) to sqrt(r) by a geometric mesh of relative step 1/sqrt(y+1). The radial count is O_d(sqrt(y+1)[1+log^+(n/(y+1))]); omit the band if empty. Round to a vector at Euclidean distance O_d(||λ*||/sqrt(y+1)). The loss in F_t is bounded by O_(d,ε)(1), using its zero optimum gradient and the global Hessian upper. This argument does not require the vector's rounded coordinates all to lie on one side of the optimum.

If some logit instead has magnitude ≥1 (including an absent empirical cell), then t=O_(d,ε)(y+1). Group that label and the pivot. Their true conditional proportions are each ≥ε, the observed pair count is ≥t/d, and the within-pair log-odds mismatch ≥1 implies a constant lower bound on its binary KL by the same odds-gap argument as in the bulk binary proof. The chain rule bounds the pair's weighted KL by D_t, proving the t bound. Every positive logit is at most log(1/ε) because the pivot count is maximal. Therefore use coordinate meshes of size O_(d,ε)(sqrt(y+1)): ordinary mesh of that inverse density on bounded logits, and equally spaced exp(λ/2) downward for the large negative ones. For a positive count k_i, k_i=A_iρ exp(λ_i), ρ the pivot's count-to-budget ratio, and A_iρ≤t/ε=O_(d,ε)(y+1). Thus the geometric error estimate in exp(λ/2) from the binary proof bounds k_i δ_i² by O_(d,ε)(1). A zero cell is represented by the smallest positive exp(λ/2) grid point, with normalization loss O_(d,ε)(1). The [downward dual loss formula](RANDOM-BUDGET-CATEGORICAL-UPPER.md) adds those errors. The product grid size in this case is O_(d,ε)((y+1)^(r/2)).

Together, trying finitely many pivots, the predetermined shell family has size
```
O_(d,ε)((y+1)^(r/2)[1+log^+(n/(y+1))]).
```
Ville applied to each fixed likelihood and summation over shells gives a tail upper of this expression with y replaced by x≥1 times C exp(−x). Uniformly D_t≤n log(1/ε) on eligible paths. The polar grid is the reason there is one log-time factor, not a product over coordinates.

## Iid lower: local multinomial shells

For iid uniform categories put p=(1/d,...,1/d), Z_t=K_t−tp, and I(w)=KL(p+w || p) on the r-dimensional zero-sum hyperplane E with its Euclidean norm. For real t≥C_d(x+1) and y between x−1/4 and x+9/4, let
```
B(t,y)={v∈E : t I(v/t)≤y}.
```
Only feasible p+v/t are included. Choose C_d large; these bodies are inside a compact neighborhood of p after dividing by t, as follows from strict convexity and the global quadratic lower from the entropy Hessian. On that neighborhood the Hessian of I is bounded above and below by positive constants, and ∇I(0)=0 on E. Along each unit direction ω, its radial boundary b(t,y,ω)≈_d sqrt(ty), and
```
∂_y b ≍_d sqrt(t/y),    ∂_t b ≍_d sqrt(y/t).
```
The first follows from the derivative in b; for the second, the negative derivative of t I((b/t)ω) at fixed b has magnitude comparable to ||bω/t||², by integrating its Hessian along the radial segment. Thus both derivatives have the stated signs and uniform magnitudes. Polar volume gives size Θ_d(t^(r/2)x^(r/2−1)) for any fixed-width shell around level x≥1, using two fixed positive internal levels separated by a constant. The same count holds for the lattice points of Z_t in the shell H_t={x≤D_t≤x+2}: in the first r integer coordinates the lattice is a translate of Z^r, with fixed-size cells. The gradient in v is O_d(sqrt((x+1)/t)) throughout the slightly enlarged shell. For C_d sufficiently large a cell changes the score by at most 1/4. Therefore the union of cells centered in the shell contains the inner shell [x+1/4,x+7/4] and is contained in the outer shell [x−1/4,x+9/4]. The volume comparison transfers directly to the number of lattice points.

For each point in the shell the multinomial mass is Θ_d(t^(-r/2) exp(−D_t)) by the integer factorial bounds, with all fractions uniformly interior. Consequently
```
P(H_t) ≍_d p_x,    p_x=x^(r/2−1) exp(−x).
```
The same lattice calculation also supplies the upper count of possible endpoints for a conditional transition into a shell.

## Pair weights on the iid log-time grid

For t<u the minimum increment norm needed between the two shells is at least
```
c_d sqrt(x)(sqrt u−sqrt t) − C_d sqrt(t/x)
```
whenever this is positive. To prove it, use support functions of the convex bodies: at any unit support direction ν let v maximize projection on B(t,x). Its length is O_d(sqrt(tx)), and projection at least c_d sqrt(tx) because the body contains that radius ball. Increasing the radius along its direction from t to u therefore increases the support value by at least c_d sqrt(x)(sqrt u−sqrt t). Enlarging the earlier level from x to x+2 changes its support by at most C_d sqrt(t/x) by the radial derivative in the level. A positive lower bound for the support difference gives the corresponding ball enlargement inclusion into B(u,x). Points of the later shell lie outside its interior, proving the increment bound.

Take t_i=ceil(C'_d (x+1) exp(i/x)) through n, stopping the grid a constant factor before the endpoint if needed due to rounding. For x≤c_d n with sufficiently small c_d, this gives M≈_d x log(en/x) sites and logarithmic gaps for lag l within constant factors of l/x. For bounded x a single site already proves the claimed min-bound, so assume x greater than a dimension-dependent constant. For all but a fixed number of initial lags the positive increment lower absorbs the shell-width subtraction when log(u/t)≤1. For log(u/t)≥1 the subtraction is also absorbed, since x is sufficiently large. Independent future increments and a coordinate union of Hoeffding bounds yield
```
P(H_t ∩ H_u) ≤ C_d p_x exp(−c_d x min(log(u/t),1))
```
on those pairs: the squared increment lower divided by u−t is at least c_d x (sqrt(u/t)−1)/(sqrt(u/t)+1). The omitted fixed number of nearby lags use the trivial O(p_x).

When u/t≥C_d(1+x)², further bound a pair by C_d p_x². For a fixed earlier shell vector v and later endpoint z, the independent future increment z−v has length u−t and remains in the uniform interior region of the simplex after normalizing. By convex homogeneity of the perspective and the tangent inequality at z/u, its rate obeys
```
(u−t) I((z−v)/(u−t))
  ≥ u I((z−v)/u)
  ≥ u I(z/u)−∇I(z/u)·v
  ≥ x−C_d.
```
Here the gradient error is O_d(x sqrt(t/u)). Each conditional endpoint probability is at most C_d u^(-r/2) exp(−x) by the factorial bound. There are O_d(u^(r/2)x^(r/2−1)) such endpoints by the shell count, hence the conditional later-shell probability is O_d(p_x), as claimed.

Sum pair weights for the count of shell visits. Fixed and near lags cost O(p_x) per site by a geometric series; middle lags cost O(p_x x log(e+x) exp(−c_d x))=O_d(p_x); far pairs cost O(M² p_x²) altogether. The second moment is O_d(M p_x+(M p_x)²) and the mean is Θ_d(M p_x). Cauchy–Schwarz gives one-process lower
```
P(max_(t≤n) D_t ≥ x) ≥ c_d min(1,x^(r/2) log(en/x) exp(−x)),
   1≤x≤c_d' n.
```
All these paths are eligible because their reference p is fixed and uniform.

## Integrate

For the first regime split the exponential tail integral at x_b; near that cutoff L x_b^(r/2) exp(−x_b) is of order one. Upper and lower tails over a window of length T give the factor T for s≥1/2, and smaller s are covered by concave powering of the upper and one crossing lower, with T bounded. For x_b≤T≤n obtain the upper using change of variable x/T and log^+(n/x)≤log^+(n/T)+log^+(T/x), whose extra logarithm has finite exponential integral after the power. Integrate the lower over [T,2T] for T≤c_d'n/2; above that use monotonicity and the lower at that constant multiple of n. For T≥n the upper is the integral of x^(r/2)[1+log^+(n/x)] to the deterministic bulk cutoff O_ε(n), giving n^(r/2+1); the iid lower at T=c_d'n/2 already has that order. Finally conditional vertex rounding preserves the whole realized budget path, hence the time subset. The untruncated exponential of its maximum is a convex function of the concatenated count vectors, transferring the upper to arbitrary simplex observations without transferring tail indicators directly.

## Exact auxiliary controls

The independent integer coefficient check verifies 1,081,225 multinomial convolution products and 55,750 bridge cells, for d=3,4. The convex shell volume, concentration and asymptotic moment arguments are analytic.

```js
let multiplications=0, cells=0;
function row(n,d){
  let f=[1n]; for(let j=1;j<=n;j++)f[j]=f[j-1]*BigInt(j);
  let R=new Map();
  function go(l,a,b){ if(l===1){let q=[...a,b];R.set(q.join(","),[q,f[n]/q.reduce((v,k)=>v*f[k],1n)]);return}
    for(let k=0;k<=b;k++)go(l-1,[...a,k],b-k);
  }
  go(d,[],n);return R;
}
for(let d of [3,4])for(let t=1;t<=10;t++)for(let h=1;h<=10;h++){
 const A=row(t,d), B=row(h,d), C=row(t+h,d), D=new Map();
 for(const [x,wx] of A.values())for(const [y,wy] of B.values()){
   let q=x.map((v,j)=>v+y[j]).join(",");
   D.set(q,(D.get(q)||0n)+wx*wy); multiplications++;
 }
 for(const [q,[_,w]] of C){if(D.get(q)!==w)throw Error("multinomial bridge");cells++}
}
console.log({multiplications,cells});
```
