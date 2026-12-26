# Sharp regular-sector critical running maximum and a new near-critical lower bound

Written proof, not Lean-verified or independently reviewed; no priority claim. Let
`H_reg(n,s) = sup E[max_{t≤n: A_t,t−A_t≥1} exp(s D_t)]`, with empty maximum zero, for the adaptive binary score. Write L=log(en) and T=(1−s)^−1, allowing T=∞ at s=1. For n≥2,
```
H_reg(n,s) ≥ c min(n sqrt(T), n^(3/2) L^(1/4))    (T≥n).
```
Together with the [critical energy upper](RANDOM-BUDGET-REGULAR-MAXIMAL-ENERGY.md), this proves the exact order Θ(n^(3/2) L^(1/4)) at criticality and already for T≥n sqrt L. Total regular-budget terminal and genuine bounded-stopping moments at criticality are only Θ(sqrt n L^(3/4)) by the [regular stopping theorem](RANDOM-BUDGET-REGULAR-CRITICAL-SHARP.md). For the full hindsight maximum the new lower is Ω(n sqrt T) on n≤T≤n sqrt L, stronger than separately taking the earlier fair-coin and sparse bounds in the interior of this interval. Matching full upper in that interval remains open.

The main point is that unlike in the small-budget lower proof, one cannot use the event that no more rare successes occur after the evaluated hit: the future budget can grow polynomially. Instead, successive count-hit payoffs have rapidly decaying pairwise overlap even when many future successes are probable. This allows summing a linear number of tilted hit weights in the relevant count scale.

## A constant-rate payoff overlap lemma

Fix an activated history after which the actual probability is a known constant p at each step, and the total budget at time t is exactly tp. Let K>0, 0<η<1 be a fixed absolute constant, and consider integer count targets in [aK,bK] for fixed 0<a<b. Take n large enough that this interval is nonempty. Define X_k to be exp(s D_{σ_k}) at the genuine kth rare hit σ_k if it falls in [η n,n], and zero otherwise. Suppose the activation is before ηn, and throughout the real rectangle t∈[η n,n], k∈[aK,bK] the fraction satisfies k/t≤1/2 and p≤aK/(2n). Suppose also log(k(1−p)/((t−k)p))≤C R there, for R≥1, and s≥1/2. Here C and all constants in this lemma may depend on a,b,η. Then for R sufficiently large and p R n/K sufficiently small,
```
E[max_k X_k | activation] ≥ (1/2) Σ_k E[X_k | activation].
```

Indeed put F(t,k)=t KL(Bernoulli(k/t) || Bernoulli(p)). At fixed k, ∂_t F=log((1−k/t)/(1−p))≤−aK/(2n), using log(1−u)≤−u. At fixed t, ∂_k F=log(k(1−p)/((t−k)p))≤C R. If both evaluated hits occur and d=l−k>0,
```
F(σ_l,l)−F(σ_k,k) ≤ C R d − aK(σ_l−σ_k)/(2n).
```
Choose M so that aM/2≥C+4. On late pairs with σ_l−σ_k>M R n d/K, the ratio X_l/X_k≤exp(−2R d)≤(1/8)^d for R large. On early pairs, condition at σ_k. There must be at least d successes in the next floor(M R n d/K) trials (or in fewer if the horizon comes first). Its conditional probability is at most (e M p R n/K)^d by the binomial factorial-moment bound. For M p R n/K≤1/16 it is at most (3/16)^d. Both estimates bound the expected minimum by E[X_k] times their respective factors, even if the larger payoff is much larger. Summing over d costs less than 1/2 since Σ_{d≥1}[(1/8)^d+(3/16)^d]<1/2. The pointwise inequality max x_i≥Σx_i−Σ_{i<j}min(x_i,x_j) for nonnegative values completes the claim. This argument uses the original Bernoulli transition law for overlap, not the normalized urn law below.

## Construct the activated histories

Take an absolute R_0 sufficiently large, and first consider R_0≤R≤log(n)/100. Let I=floor R, θ=γ/sqrt R, K=nθ with γ a small positive absolute constant. At step j=1,…,I, if no rare hit has occurred, use rare probability e^(−10R)2^j. If none occurs, continue common. Use only first hits at j∈[I/2,I], j≥2. Use the exact two-count weight
```
W_t = exp(t) sqrt(t) (k−1)! (t−k−1)! / [A_t^k (t−A_t)^(t−k)].
```
The first hit at j has expected W_j mass bounded below uniformly: its chance relative to its accrued budget is at least a fixed constant and the no-prior-hit probability is bounded below. The remaining coefficient in W_j is bounded below by the factorial comparison. This is precisely the [geometric-introduction computation](RANDOM-BUDGET-REGULAR-BOOST-LOWER.md), with only the ladder scale changed.

For j more steps after a first hit, choose p=A x/(1−x) with x=θ/k. In the normalized W transition this sets the rare numerator to θ. The common numerator is 1+O(θ) as long as k≤C_* jθ and t∈[j,2j], so the log total factor is at least −C(θ²+1/j). The proof is the same elementary bound log(1−u)≥−u−C u² from the [boost lemma](RANDOM-BUDGET-REGULAR-BOOST-LOWER.md); all A here are exponentially small in R. Since jθ²=O(1), its product is bounded below. Under the normalized transition, while k≤C_* jθ its rare probability is between cθ and Cθ. Binomial comparison gives a positive-weight event with count k_0 between c jθ and C jθ at time 2j and no cap violation. Consequently the total W_{2j} mass of such good activation histories is at least c for each j. All warm-up paths have budget multiplied by at most exp(C jθ); all warm-up probabilities are less than one.

After time 2j switch permanently to p=A_{2j}/(2j), so every future budget A_t=tp regardless of the observed path. For all considered histories and sufficiently large R, the ladder and warm-up bounds give
```
exp(−11R) ≤ p ≤ exp(−8R).
```
For the lower, A_{2j}≥exp(−10R) and 2j≤2R; for the upper, A_{2j}≤exp(−10R)2^{I+1} exp(C Iθ), with Iθ=O(sqrt R). Thus p R n/K≪1 uniformly. On [ηn,n] both budgets are regular for large n, since R≤log(n)/100 and p≤1/2.

## Recover all count hits, then combine them in the original measure

Fix a good activation history. The [exact W normalization](RANDOM-BUDGET-REGULAR-BOOST-LOWER.md) at p=A_t/t has total step factor e(t/(t+1))^(t+1/2), whose product on every prefix of the remaining horizon is bounded below. After dividing it out the law is the Pólya urn with its Beta(k_0,2j−k_0) mixture of iid rates. Its mean is within absolute constant factors of θ and its second moment is at most twice the squared mean, so Paley–Zygmund and Markov give a fixed positive chance that the mixture rate lies between cθ and Cθ. Select fixed a,b,η with 0<a<b<c/4 and η C<a/4. With probability bounded below under the normalized law, the count at floor(ηn) is below aK, and the final count exceeds bK. This follows by binomial concentration at the two times uniformly on the mixture interval: k_0=O(Rθ)=o(K), while the horizon times θ diverges. Therefore every target k∈[aK,bK] is hit at an evaluated time with probability bounded below, uniformly in the good activation. Choose γ small enough to have bθ/η<1/2 for all R. The other rectangle conditions of the overlap lemma follow from the exponential range of p.

At any evaluated hit exp(D_t)/W_t≥c sqrt K by the factorial comparison (k≈K, k≤t/2), and D_t≤k log(k/(tp))≤C R K. If T≥n sqrt R, the subcritical factor exp(−D_t/T) is bounded below by an absolute constant. At the hit, the normalizing step-factor product is bounded below as at a fixed time; explicitly sum over the disjoint finite cylinders on which the hit occurs. Hence E[X_k | activation]≥c W_{2j} sqrt K for every target. The overlap lemma, conditionally on that history, gives ≥c W_{2j} K^(3/2) for their maximum. Integrate W_{2j} over the good histories; first hit times are disjoint in the original measure. There are Θ(R) such times. The contribution is Ω(R K^(3/2))=Ω(n^(3/2) R^(1/4)).

For T/n≥sqrt R_0 choose R=min((T/n)^2, log(n)/100), including the critical endpoint by the second value. This gives the theorem after absorbing the fixed factor 100. If 1≤T/n<sqrt R_0, the fair-coin lower at T=n gives Ω(n^(3/2)) on regular times by monotonicity and suffices up to an absolute factor. Bounded n can be absorbed by constants using an admissible deterministic fair policy at any n≥2. The lower uses only categorical observations. No change to the existing conditional vertex-rounding upper is needed.
