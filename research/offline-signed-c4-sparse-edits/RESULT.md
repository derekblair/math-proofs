# Exact arbitrary-order signed four-cycle prefixes with sparse editable support

Fix a characteristic-zero field. A weighted simple undirected graph on n vertices starts with arbitrary signed weights. The complete chronological stream of t additive single-edge edits is available. Output the exact delta of the *non-induced* four-cycle polynomial per edit (each undirected simple four-cycle counted once, with its four edge weights multiplied). Signed cancellation, arbitrary chronology, reversed endpoint presentation, and repeated edits all are allowed. Relative deltas are in scope; an absolute initial total would require an independent initialization or computation.

Let Q be the graph of distinct ever-edited pairs, q=|Q| and Δ its maximum degree. It can be extracted in one pass, not supplied as a certificate. For any integer block size s≥1 the algorithm takes

    O(n^(9/4+ε) + q² + t + tΔ² + ts + MM(ceil(t/s),q,q)),

up to log factors in deterministic label bookkeeping. MM means the total rectangular scalar arithmetic including input/output assembly; the dense state and snapshots are charged below. This is not an update bound for online streams. It is not an unrestricted dynamic result or a literature-priority claim.

## Pair kernel and exact residual

Let A be the fixed symmetric matrix with zero diagonal formed by removing all Q edges from the initial graph. The time-dependent vector x indexed by Q carries the current full values of Q edges, including any nonzero initial values. For query e=uv, the derivative of the four-cycle polynomial is the sum of weights of all length-three **simple** u-to-v paths: the four-cycle itself is recovered uniquely by adding the query edge. Let a0[e]=(A³)[u,v]. This is exactly the derivative contribution from cycles with only one editable edge: every non-simple length-three walk with nonzero weight would have to use a diagonal arc or A[u,v], both zero. Compute A² and A³ by two square products.

For distinct e,f∈Q the following matrix K gives the derivative coefficients for the case with exactly two editable edges (including e):

* If e=(u,v) and f=(u,w) share u, then K[e,f]=(A²)[v,w]. A four-cycle containing both must close the two nonshared endpoints through one further vertex using fixed edges. A repeated endpoint gives a zero term: v or w introduces a diagonal, and u introduces editable edges set to zero in A.
* If e=(u,v) and f=(a,b) are disjoint, then K[e,f]=A[u,a]A[v,b]+A[u,b]A[v,a]. These are the two possible cyclic connections of opposite editable edges.
* Set K[e,e]=0.

The entries are built in O(q²) time after A². Their signs are ordinary field signs, not binary support estimates. The contribution with exactly two editable edges at query time is (Kx)[e].

The residual contains exactly those simple u-to-v paths whose three edges contain at least two Q-edges. Partition them by the lexicographically first pair of mutable path positions, writing the path u-a-b-v. For first and middle editable, try a∈N_Q(u), b∈N_Q(a). For first and last editable, try a∈N_Q(u), b∈N_Q(v) and require the middle edge not in Q. For middle and last editable, try b∈N_Q(v), a∈N_Q(b) and require the first edge not in Q. Reject repeated vertices, and use the current exact product of three weights (a missing pair contributes zero). Total work per query is O(Δ²) and these three cases never double count a path, even when all three edges are editable. Multiply the sum of all the derivative terms by the original edit value. All terms are evaluated in the strict pre-edit state.

## Boundary-stack processing and the exponent

Before each chronological block of s edits, materialize its exact length-q boundary vector x; build the stack by a preliminary replay with O(t+q ceil(t/s)) work. Multiply the stack by the symmetric K in one rectangular product. At query processing, add to the boundary coefficient the effect of the fewer than s strictly earlier block edits by scanning their signed deltas and reading the fixed K entries. The second replay maintains x for residual lookups. This gives the displayed formula: snapshot and output reads/writes fit the rectangular input/output size. No digit-packing, numerical approximation, output sparsity, or subcubic scalar implementation is assumed.

For t=Θ(n²) and q=O(n), use s=ceil(n^d) with d=(5−sqrt(7))/4. Stack shape is (2−d,1,1) in n-exponents. By symmetry of dimension exponents and the fixed-field rectangular bound ω(1,k,1)≤1+k+1/(4k) for k≥1/2 ([Amanov–van den Berg–Zuiddam §4.4, §4.6](https://arxiv.org/html/2610.30054v1)), its exponent equals at most 3−d+1/(4(2−d))=2+d. Thus total time is O(n^((13−sqrt(7))/4+ε))≈O(n^2.588562+ε) whenever Δ²=O(n^d). Matchings and all bounded-degree editable topologies with q=O(n) satisfy it, and the immutable graph may still be dense and arbitrary.

A wider regime also gives a strict subcubic exponent. For any fixed 0≤γ<2sqrt(3)−3≈0.4641, if q=O(n^(1+γ)) and Δ=O(n^γ), take s=n^(1−η) for sufficiently small fixed η>0. For γ>0 choose η<γ; the stack dimensions are (a,b,b) with a=1+η, b=1+γ and a/b≥1/2. The same bound after normalization and symmetry is a+b+b²/(4a); at η=0 this is 1+(1+γ)+(1+γ)²/4<3. The small-η continuity, q², tΔ² and ts terms remain strictly subcubic. For γ=0 use the preceding concrete exponent. These claims are relative to an explicit baseline, not optimality.

## Comparison and limitation

A direct exact weighted dense baseline maintains the full square W² of the current adjacency W. An edit to uv changes it by WE+EW+E², where E has the one mirrored pair's delta, so only O(n) entries need update. Query (W³)[u,v] by one length-n dot and subtract

    W[u,v] · ((W²)[u,u] + (W²)[v,v]) − W[u,v]^3

to remove the two repeated-vertex cases and restore their intersection once. This gives O(n^(9/4+ε)+tn) arithmetic, i.e. cubic on the dense temporal workload. The sparse-editable support result improves this baseline's exponent even though the old graph may not be sparse. This is not a comparison to the best possible specialized dynamic algorithm.

General exact online unweighted (Boolean graph) counting is a different model. [Hanauer–Henzinger–Hua](https://arxiv.org/abs/2106.15524) provide dynamic small-pattern baselines; [Assadi–Shah, Theorem 1 and the layered three-path reduction](https://arxiv.org/html/2504.10748v1) give a polynomial improvement over m^(2/3) update time for online four-cycle counts. Their chunk matrix products and the reduction to length-three paths are important prior techniques, not new here. We do not claim to improve their unrestricted parameter bound, derive an online result, or solve the hard middle-term batching problem for arbitrary Θ(n²) edited pairs. In that regime explicit K itself would cost Θ(n⁴), and one must fall back to the direct dense baseline or a genuine different approach.

## Replay

Run python3 replay.py. Exact rational and signed inputs check all three residual cases, orientation-normalized edited pairs, repeated edits, cancellation, and a dense-old matching workload where the residual vanishes identically. Small instances compare each coefficient with a separate literal simple-path sum and every delta with independent full weighted-four-cycle enumeration. Naive reference matrix products are used only for correctness. The replay tests correctness, not the asymptotic arithmetic cost, and does not include Lean verification.
