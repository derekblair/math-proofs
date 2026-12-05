# Critical categorical KL on the near-vertex budget region

Written upper bounds, not Lean-verified or independently reviewed. For r+1 fixed labels, select label 0 as a baseline. On the event A_i≤1 for every i=1,…,r, the critical contribution E[exp(D)1_event] is O(n^(5/4)) for r=1, O(n^(5/2) log n) for r=2, and O_r(n^((3r−1)/2)) for r≥3. These are sector bounds, not uniform categorical upper bounds. The common-baseline lower proof already works with arbitrarily small nonbaseline budgets.

## Sparse supermartingale

For nonbaseline counts k_i, put K=∑k_i and C_k=(1−K/n)^(n−K)∏ k_i^k_i, with 0^0=1. On the budget event and for n≥2r,
```
exp(D) ≤ exp(2r) C_k ∏ A_i^(−k_i).
```
Indeed the dropped baseline denominator is (1−∑ A_i/n)^(-(n−K)) and contributes at most exp(2r). Zero budgets force zero counts almost surely.

Define V_{0,k}=C_k. With m steps left set V_{m,k} to the supremum over independent x_i∈[0,1) of
```
∏ (1−x_i)^k_i · [V_{m−1,k}+∑ x_i V_{m−1,k+e_i}].
```
Permit x_i=1 as a limit when k_i=0. At current predictable budgets a_i, the normalized potential V_{m,k}∏ a_i^(-k_i) dominates its conditional next expectation: put x_i=q_i/(a_i+q_i) for next probabilities q_i, drop the baseline factor 1−∑q_i, and use exclusive outcomes. If a_i=q_i=0 use x_i=0, force k_i=0 and use the empty power 1. If a_i=0<q_i then k_i=0 and x_i=1, with the same continuation inequality by a limit. This bounds the sector by exp(2r)V_{n,0} from initial zero budgets.

## First-success schedules and a scalar Chernoff grid

Divide the value for a count state by ∏_{i:k_i>0}(k_i−1)!. The stay branch has multiplier P=∏(1−x_i)^k_i. Increment branches have multiplier P k_i x_i if a label is already present, and P x_i if it is new. For any policy in this normalized recursion, split terminal weights by the schedule of first appearances of each observed nonbaseline label, including their identities. Fix a schedule with h≥1 appearances, earliest at step t. Each required first appearance costs at most 1 and consumes a step; before t unprescribed nonbaseline increments are forbidden. At each other step the allowed ordinary increment count has tilted weight at most
```
P(1+exp(λ)∑ k_i x_i)
 ≤ exp(−z)(1+z exp(λ))≤exp(λ−1+exp(−λ)),  z=∑ k_i x_i.
```
Here only currently present labels may increment, and λ≥0. The number of ordinary steps after the first appearance is m=n−t+1−h. As in [the binary critical upper](RANDOM-BUDGET-CRITICAL-UPPER.md), the ordinary increment count r′=K−h in the remaining killed chain has fixed-tilt expectation at most 1 after normalizing by exp(mψ(λ)). The h first appearances do not enter r′ or m. Schedule constraints just discard other branches and do not require any conditioning that would change the step bound.

Put N=n−h and i=N−m=t−1. Stirling bounds the normalized terminal value by C_h(r′+1)^(h/2) exp(g_N(r′)): use ∏sqrt(k_i)≤(r′+h)^(h/2), and g_n(K)−g_{n−h}(K−h)=h+(n−K)log((n−h)/n)≤h. This uses the same g_b(r′)=r′+(b−r′)log(1−r′/b) as the binary proof. For fixed t there are O_r(n^(h−1)) possibilities for the rest of the schedule. The all-baseline schedule contributes only 1.

When m≤N/2, the Chernoff tail and summation by parts give O_h(N^(h/4)) for each schedule: for r′≤N/2 the discrete derivative of the terminal envelope costs at most a constant times ((r′+1)^(h/2−1)+(r′+1)^(h/2+1)/N) times exp(g_N(r′)), while g_m(r′)−g_N(r′)≥r′²/(4N). Sum by the sqrt N scale.

When m>N/2, group the remaining gap j=m−r′ by ceil(sqrt j) as in the binary upper. The same one-tilt-per-group constant loss gives a weight cap proportional to the supremum of (r′+1)^(h/2) exp(−i r′²/(2N²)) in each group. For r′≤m/2, group width is at least order sqrt N except clipped boundaries. Split r′ into intervals of length T=N/sqrt(i+1), and sum the resulting Gaussian-weighted bounds. This gives O_h(T^(1+h/2)/sqrt N)=O_h(N^((h+1)/2)/(i+1)^((h+2)/4)). For r′>m/2 all O(sqrt N) groups together give O_h(N^((h+1)/2) exp(−i/32)).

Summing over t and multiplying by O_r(n^(h−1)) schedules per first time yields O(n^(5/4)) when h=1, O(n^(5/2) log n) when h=2, and O_h(n^((3h−1)/2)) when h≥3. The finite sum over h≤r gives the stated sector result. A 10,000-case floating diagnostic found no violation of the scalar tilted multiplier bound; the proof is analytic.

For three total labels the near-vertex upper is one log factor from the existing matching-power lower. Cases with two or more macroscopic budgets, and the potential loss from counting later first appearances at their full capacity, are not addressed by this argument.
