# Extension: exact reset schedule under overlapping interval snapshot caps

This extends the independent-channel threat model in ../PROOF.md. Retain the stated passive snapshot gate, independent receiver seeds, fixed public reset schedule, honest authenticated restarts, forward erasures and independent epoch secrets. The only change is what the adversary may ask the snapshot interface to disclose, not any new KEM claim. Model an integer count x_i of distinct receiver identities captured at epoch i with 0≤x_i≤n. Fix any list of restrictions of the form Σ_{i=a..b} x_i≤B_[a,b], each B an integer ≥0. Intervals may overlap arbitrarily, may be of variable width, and may include individual per-epoch budgets. Captures remain free to select arbitrary identities given the authorized count profile, including choosing adaptively which identities to inspect subject to all caps. There is no independent per-node cap here.

## Simultaneous extremal suffix profile, exactly

Fix a target epoch e. Only captures through e are useful; a profile with zero later entries is feasible whenever any same prefix can be extended, since all caps are upper bounds. Shorten an interval that crosses e by replacing its endpoint with e. Reverse the epoch order e,e−1,…,1, and let y_h count the newest h snapshots, with y_0=0. Every interval cap becomes a difference inequality y_v−y_u≤B with 0≤u<v≤e; include adjacent forward caps y_(u+1)−y_u≤n and adjacent backward caps y_u−y_(u+1)≤0. Add a directed edge u→v of weight B for each inequality. Let d_h be the shortest distance from vertex 0 to vertex h. All edge weights are nonnegative, and adjacent forward edges make every vertex reachable.

For any feasible y, telescope the inequalities along any path from 0 to h to get y_h≤d_h. Conversely the triangle inequality d_v≤d_u+B holds on every edge. d_0=0, and the adjacent inequalities imply 0≤d_(u+1)−d_u≤n, so the distances themselves are feasible integral cumulative snapshot counts. Thus a single feasible adversarial profile simultaneously attains every supremum
    
    β(k,e) := maximum total captures in epochs k+1,…,e
             across globally feasible profiles
             = d_(e−k).

The prefix data are sufficient for this claim: future counts in the achieving profile can always be set to zero without violating any cap. This also follows from pairwise closure of feasible vectors under pointwise max of their cumulative count vectors: if y_v and y'_v each obey their own edge, whichever one is larger is bounded by max(y_u,y'_u)+B. The shortest-path solution additionally gives an explicit polynomial algorithm (nonnegative Dijkstra per target, O(E·(E+C)log(E+1)) arithmetic comparisons for E epochs and C cap constraints, plus O(E²) scalar Bellman edges).

Consequently a chosen set C of receiver identities is taintable precisely when |C∩Y_h|≤β(e−h,e) for every h, with Y_h from the base theorem's reset schedule. Necessity uses the same nested time windows. For sufficiency use the single dominating count profile's slots and perform the nested left-to-right matching from the base proof; drop unused slots. Dropping any snapshots cannot make a cap infeasible. Thus the exact max-taint formula is min_h(n−|Y_h|+β(e−h,e)), for each target e. In particular metadata knowing the cap matrix does not enlarge the permitted capture histories. As an algebraic negative control, arbitrary *noninterval* subsets are not covered: take three epochs in reverse order and binary x with x_1+x_2≤1 and x_1+x_3≤1. Maximal prefix totals are (1,1,2), but the shortest-age-1 plus age-3 two-target set is not capturable: using a slot in epoch 1 forces all other entries zero. This demonstrates why substituting arbitrary independent scalar worst-case suffix upper bounds could give a false necessity claim.

## Arbitrary absolute clock cap system: exact finite Bellman rule

For initial clean seeds, constant cardinality q<n and E finite, let B(e) be the minimum cost of a fixed reset schedule through e, or infinity if none. Cap system is fixed throughout, including its restrictions crossing e. B(0)=0. If β(0,e)≤q then B(e)=0. Otherwise
    
    B(e) = min over 0≤k<e with β(k,e)≤q of
                 B(k) + (n−q) + β(k,e).                 (1)

Proof: every safe target e without a clean-prefix certificate needs a suffix of length h=e−k strictly less than e, so that suffix contains actual reset operations. It contains at least n−q+β(k,e) distinct resets, plus a necessarily safe prefix through k. Conversely, for any finite right-hand term, after an optimal prefix burst-reset exactly n−q+β(k,e) distinct identities at k+1, and do not reset through e. For j in the block, monotonicity β(k,j)≤β(k,e) follows by maximizing over the same global feasible profiles and using nonnegative counts. Thus the same reset cohort certifies safety at every intermediate j. The chosen burst size is ≤n; a k=0 term cannot occur on the nonclean branch because β(0,e)>q. If no finite term exists, the target is infeasible. This proof uses exactly the original cost of one independent secure reset, not path length in a refresh graph.

For additive f_i, write cumulative P_e=Σ_i≤e f_i. The same rule is B(e)=P_e+n−q+min(B(k)−P_k) over this moving interval of k's. Nonnegative f_i permit a monotone deque, O(E) arithmetic, and the base theorem's strongest explicit solution F+(n−q)k_count by greedy suffix partition supplies an independent simpler implementation. Arbitrary interval caps do not give that additive expression.

## Stationary rolling windows: exact mean and simultaneous peak

Suppose admissible constraints are homogeneous nonnegative count ceilings by interval length: every interval of length ℓ respects the same b(ℓ), where the known cap function is nondecreasing (and need only be specified for lengths with a nontrivial cap). Thus feasible interval profiles can be padded by zeros without failing any larger cap, and the maximum number β(h) achievable on any h successive slots is position-independent, including from the clean start. β is nondecreasing. Let H=max{h≥0:β(h)≤q}. If it is infinite then no reset is needed; if H=0 even full reset before a capture epoch cannot be safe. Otherwise exact asymptotic mean and achievable peak are

    μ = min_{1≤h≤H} (n−q+β(h))/h ,     peak = ceil(μ).    (2)

Lower: follow disjoint certificate suffixes back from an arbitrarily distant epoch until reaching clean prefix length ≤H. Each suffix of length h≤H costs at least n−q+β(h)≥μh. Divide by horizon and let it grow. Any fixed integer peak bound is at least ceil μ. Upper: take the actual minimizing h*, L=n−q+β(h*)≤n; use periodic counts in floor(L/h*) and ceil(L/h*), sum L over every full period. Pick consecutive identities in the same cyclic roster stream. Any h* consecutive epochs contain exactly L distinct reset identities, hence certify safety after the clean startup; every identity is refreshed infinitely often. Average μ and peak ceil μ both hold, without equivalence to an average-only capture model.

Under the particular caps of f per epoch and no more than B in any interval of length at most w, with 0≤B≤fw, we have
    
    β(h) = B floor(h/w) + min(B, f(h mod w)).

Upper follows by partition into w-blocks and one tail. For equality take the periodic length-w vector that front-loads B units at per-epoch cap f and assigns zero to the end, truncate to h, and zero-extend outside the test segment. Every length-w window before truncation has total B; shorter windows have no larger sum. These are not mere per-epoch additive bounds.

Example n=64, q=39, f=4, w=3, B=5. H=22 because β(22)=39 and β(23)=40; nevertheless μ is attained at h*=21, not h=22. For h≤21, β(h)≥5h/3, giving (25+β(h))/h≥5/3+25/21=20/7 attained at h=21. At h=22 it is 64/22>20/7. Exact reset payload is 60 independent resets per 21 epochs with peak three, under the specified stricter rolling snapshot model. Do not compare this to the prior 61-per-nine number as a protocol improvement under the same adversary: that earlier fixture allowed four captures every epoch without any rolling cap. β computation is graph/rank optimization, not a new security primitive.

## Replay and provenance

Same primary cryptographic sources and scope as the base theorem. Difference graphs, matchings and Bellman recurrences are classic methods; the result is the exact composition for this threat model, not a bibliographic priority claim. Save `interval_check.py` and `IntervalCaps.lean`; run `set -e -o pipefail`, `python3 -B interval_check.py` and pinned Lean 4.27.0 `lean --stdin < IntervalCaps.lean`. Python's exact independent controls enumerate all fixed reset schedules and actual subset snapshot histories on small absolute interval systems, not just the same recurrence; separately enumerate feasible count vectors to certify the simultaneous shortest-path profile and check the stationary formula plus the noninterval negative control. Lean checks pointwise-max difference-inequality closure and example arithmetic only. The full graph and Bellman arguments are written, not mechanized.
