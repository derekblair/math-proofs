# Exact tradeoff when the ideal pads can be correlated

Keep the [same finite classical public-refresh model](README.md), including the same whole-pad privacy, trusted receiver and effective thresholds $t_j=r_j-2e_j$ for all positive-entropy layers. Now the pads may be arbitrarily correlated **with each other**, but they remain jointly independent of the independent secrets. Let
$$
m=n-b,\qquad d_j=t_j-b>0,\qquad L=\sum_j H(S_j),\qquad R=\sum_j H(S_j)/d_j.
$$
For a $b$-slot exposure $C$, put $U=[n]\setminus C$. Define the conditional total correlation
$$
T_C=\sum_{i\in U}H(K_i\mid K_C)-H(K_U\mid K_C).
$$
The quantity averages over values of the known pads. It is a bound on correlation in the provisioned joint distribution, not a cost of distributing or authenticating pads.

Under a worst-coalition bound $\max_C T_C\le\gamma$, let $F=\max\{L,mR-\gamma\}$. The three simultaneous sharp lower bounds are
$$
H(X)\ge F,\qquad \sum_i H(K_i)\ge nR,\qquad H(K_{[n]})\ge bR+F.
$$
The same three **global** bounds hold if only the uniform average of $T_C$ across $b$-sets is at most $\gamma$. Aligned finite-field instances attain all three at once; arbitrary rates follow by blocking and letting aligned fractions approximate the desired points. We make no exact bit-count assertion for incompatible fixed lengths.

## Converse

Fix $C$. Use the modified layer function
$$
\widetilde g_j(A)=\sum_{i\in A}H(K_i\mid K_C)-H(K_A\mid X,S_{\le j},K_C),\qquad A\subseteq U.
$$
It is nonnegative by conditional subadditivity. The normalized mean on size-$s$ subsets is nondecreasing in $s$: the normalized average of the first, modular term is constant, and conditional Han makes the normalized average of the second term nonincreasing. At $s=d_j$, the difference from layer $j-1$ is $H(S_j)$ by joint privacy and reconstruction. Sort the $d_j$ and apply the same normalized telescope as in the independent proof. This gives $\widetilde g_J(U)\ge mR$. Since
$$
\widetilde g_J(U)=T_C+I(K_U;X\mid S_{\le J},K_C)
       \le T_C+H(X\mid K_C),\qquad
\widetilde g_J(U)\le \sum_{i\in U}H(K_i\mid K_C),
$$
we have $H(X\mid K_C)\ge mR-T_C$ and $H(K_U\mid K_C)\ge mR-T_C$. Independently $H(X\mid K_C)\ge L$: all pads recover all secrets, which were independent of the full pad vector, so $H(X\mid K_{[n]})\ge L$. Joint privacy and all-pad recovery similarly give $I(S_{\le J};K_U\mid X,K_C)=L$ and hence $H(K_U\mid K_C)\ge L$.

Average the conditional marginal sum inequality over $C$ and use $H(K_i\mid K_C)\le H(K_i)$ to get $\sum_iH(K_i)\ge nR$. For the joint pad cost, in a uniform random ordering let $a_j$ be the average entropy of its $j$th pad conditioned on the preceding pads. The increments are nonincreasing by dropping a conditioning variable and symmetry of the uniform ordering, exactly the elementary proof of Han used in the main note. The size-$b$ uniform average of $\sum_{i\in U}H(K_i\mid K_C)/m$ is $a_{b+1}$, so $a_{b+1}\ge R$. Thus the average of $H(K_C)$ is at least $bR$. Add the average lower bound on $H(K_U\mid K_C)$ using $H(K_{[n]})=H(K_C)+H(K_U\mid K_C)$. This proves the joint bound even under average conditional correlation. The public bound under the same average hypothesis follows by averaging the pointwise inequalities.

At marginal-pad optimum, each outside pad is independent of each group of $b$ other pads, because the conditional and unconditional marginal sums are then equal for every $C$. Hence all groups of at most $b+1$ pads are jointly independent. When $b\ge1$, comparing two complements differing by one slot also forces every marginal entropy to equal $R$. This does not assert that all $n$ pads are independent.

## Achievability of the entire frontier

Work in field symbols. In a layer with effective threshold $t=b+d$, use one of two blocks carrying a $d$-symbol secret.
- **Independent endpoint.** Use the main paper's independent pads and Vandermonde message. The resource tuple (public, conditional total correlation, joint pads) is $(m,0,n)$. Total marginal pad entropy is $n$.
- **Correlated endpoint.** Provision one evaluation at each of $n$ distinct points of a uniform random degree-$<t$ polynomial. Its first $b$ coefficients are independent masking randomness; its last $d$ coefficients are an independent uniform mask vector. The dealer broadcasts the $d$ secret symbols plus this vector. Any $b$ evaluations leave the mask uniformly random, since the first $b$ coefficient-column matrix is invertible. Any $t$ true evaluations recover the polynomial; with $r=t+2e$ inputs including $e$ errors this follows by the usual Reed–Solomon distance bound. The tuple is $(d,m-d,t)$: each pad marginal is one symbol even after conditioning on any $b$ of the other pads, while the remaining joint entropy given those $b$ is $t-b=d$. Total marginal pad entropy is again $n$.

Concatenate independent blocks for independent parts of every secret layer, allocating fractions to the two endpoints. Correlation, public and joint entropies add across blocks, and every exposure set sees the same conditional consumption. If $mR>L$, choose the correlated fraction to spend up to $\min(\gamma,mR-L)$ conditional correlation, obtaining public cost $F$ and joint cost $bR+F$. If $mR=L$, the endpoints agree. Symbol alignment or asymptotically fine blocking handles arbitrary fractions as stated. This simultaneously attains all three bounds, including under the average-budget version.

The ramp endpoint is classical; see the ramp secret-sharing literature initiated by Blakley–Meadows and Yamamoto. The close [ITC 2021 broadcast secret-sharing result](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITC.2021.10) treats setup correlation using independent keys shared to specified subsets of a fixed holder size. A conditional total-correlation budget allows general correlated distributions and is not that holder-size parameter. See also the separate [secure multilevel diversity encoding model](https://arxiv.org/abs/1201.1935). Repeated indexed literature checks did not locate this exact joint public/marginal/joint model; direct Google results were not inspectable, and no firstness is asserted.

The two exact rank replays check resource optima and small conditional privacy and threshold views in ideal finite-field distributions. The Lean checks in this bundle cover the affine Vandermonde and premise-level normalized telescope, not the full Shannon converse. This is not a new deployable KEM, a concrete post-quantum security claim, or a measurement of pad provisioning costs.
