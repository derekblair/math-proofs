# Exact signed triangle prefixes sensitive to the topology and co-repetition of edited edges

Given an arbitrary initial signed weighted graph and chronological additive single-edge updates over a characteristic-zero field, output the exact edit-wise triangle changes. The initial immutable graph may be dense, connected, and structurally unrestricted. The algorithm is offline, requires no time partition or graph certificate, and treats relative deltas only.

Let Q denote the distinct edited unordered pairs, q=|Q|, and let A consist of the nonzero initial edges not in Q, of cardinality a. Let f_e be the number of edits of mutable pair e∈Q. All edit incidences count, even cancellations and zero-valued records. Let d be the degeneracy of the graph on mutable pairs only. Define

    J₂ = Σ_{support triangles T with ≥2 mutable edges}
           ( Σ_{e∈T∩Q} f_e − max_{e∈T∩Q} f_e ).

A support triangle here has all three edges in A∪Q, independent of weights at any specific time. Deterministic soft O(M + d(a+q) + J₂) work suffices, with M the supplied initial sparse input size plus chronological event count. Log factors are from dictionary/sorting and time lookups; field values are exact. This is an input-sensitive upper bound, not a claim of priority or an unrestricted exponent improvement.

## One mutable edge in a triangle

Compute a degeneracy order of Q, orient each edge forward, and retain at most d out-neighbors per vertex. At a queried edge u→v, scan the immutable adjacency of its tail u and look up each weight from the other immutable row v. This dot product is the coefficient contributed by all triangles whose only mutable edge is the query edge; it is constant over the entire stream for that edge. The scan costs Σ_u outdeg_Q(u) deg_A(u)≤2da, even if the total immutable graph has large degeneracy. For each mutable edge keep its list of occurrence indices and a difference array on that list, initialized by one range addition of the constant coefficient. No dynamic graph query is hidden in this preprocessing.

## Emit all triangles with at least two mutable edges

For two mutable edges, their common endpoint c and their immutable closing edge are unique.
* Both mutable edges oriented out of c: enumerate each unordered pair in Out(c). Retain it if its closing edge is immutable.
* One in and one out: enumerate In(c) × Out(c) and retain immutable closures. There is only one center and one assignment of inward/outward roles.
* Both in: for each immutable unordered edge uv, intersect Out(u) and Out(v). Each common out-neighbor c supplies exactly one triangle of this type.

The first two cases charge O(dq), the last O(da). For three mutable edges, emit at the earliest vertex in the degeneracy order by enumerating its unordered pairs of forward neighbors and testing closure in Q; cost O(dq). None of these four cases overlap. This is the ordinary forward-list triangle method (compare [Chiba–Nishizeki](https://doi.org/10.1137/0214017)) applied to one relation, not an arboricity bound on the full immutable-plus-mutable graph. The emitted triangles can be processed and discarded immediately. Each has J₂ contribution at least one.

## Signed coefficient changes and range adds

Store each mutable edge's initial weight (zero if absent) and cumulative signed weights on its own timestamp list, searchable for the **strict** prefix by binary search. Fix one emitted triangle and target mutable edge e. At each occurrence of e, its delta is the edit value multiplied by the two other edges' strict pre-edit weight product. There are two exact ways to add this product to e's coefficient array:

1. Evaluate directly at all f_e timestamps with strict-prefix lookups on the other edges.
2. Walk the union of the other mutable edge timestamp lists. Their joint state begins at the supplied initial weights and is constant between successive edits on those lists. At each such span, binary-search the contiguous range of e's occurrence indices in it and add the constant product to that range via the difference array. Static edges contribute their fixed value, and within a span target-edge edits cannot change the coefficient. No two distinct events share a timestamp; the strict endpoint convention is preserved. There are at most 1+Σ_{g≠e} f_g spans, taking immutable frequencies as zero.

Choose the cheaper route. Processing all target edges of the triangle costs soft O(Σ_e min(f_e,1+Σ_{g≠e} f_g)). Charging f_e for all but a largest-frequency target and the number of spans for that target bounds this by 2 J₂(T)+1≤3 J₂(T), including the initial span. Final difference-array prefix scans and multiplication by the original signed deltas take O(t) operations. Triangles with zero mutable edges never affect a relative delta; all others were covered once. Extra storage, excluding original input and streamed triangle scratch, can be soft O(M).

## When it helps, and a hostile charge

If every support triangle contains at most one hot edge (frequency above F), then J₂ ≤ 2F times the number of emitted triangles, which is O(d(a+q)) by enumeration. Thus soft O(M + Fd(a+q)) work suffices. Hot edges may, for example, form any matching with arbitrarily high individual frequencies. If a+q=Θ(M), the open regime Fd=M^α, α<5/13, improves the standard generic signed dyadic-lift upper bound M^(18/13+ε); bounded F and mutable degeneracy give near-linear work even against an unrestricted initial graph. That generic comparator uses the unweighted all-edge/range-query framework of [Duraj–Kleiner–Polak–Vassilevska Williams](https://people.csail.mit.edu/virgi/RangeQueriesAndTriangles.pdf), extended to signed masked scalar products and evaluated at the fixed-field square exponent upper bound 9/4 of [Amanov–van den Berg–Zuiddam §4.4](https://arxiv.org/html/2610.30054v1#S4.SS4). These are distinct from online dynamic results such as [Kara–Ngo–Nikolic–Olteanu–Zhang](https://arxiv.org/abs/1804.02780). No priority is asserted against algorithms in any model.

The topology-sensitive route can win even when temporal locality in the raw incident-edge score is provably absent. Let n be even, use all non-path edges as the dense immutable graph, set Q to a spanning path, edit each alternate (matching) edge once per round for n rounds, and intersperse one never-repeated remaining path edge per round until exhausted. Then M=Θ(n²), d=1, every triangle has at most one hot edge, so the new algorithm costs soft O(M). Any consecutive time block of b≤n/2 edits touches Ω(b) distinct vertices (at most a constant fraction are cold; no hot edge repeats before n/2 hot edits), and therefore sees Ω(bn) immutable live edges at its start. A longer block already sees Ω(n²). Consequently raw phase-local oracle costs Σ_B (b+h_B)^(18/13) have minimum Θ(M^(18/13)) on this family: if all blocks are short, the score is Ω(t n^(18/13)), which is at least Ω(M^(18/13)), and otherwise one long block suffices. This compares two proven cost functions, not general running-time lower bounds.

Conversely if Q is all edges of K_n and each is edited once, both d(a+q) and J₂ are Θ(n³)=Θ(M^(3/2)); this strategy is not competitive in that regime. Use the minimum against the generic oracle: the orientation and an upper estimate can be obtained cheaply, or the enumerative strategy can be cut off and abandoned after the generic time budget.

## Replay

Run `python3 replay.py`. It checks 260 exact-rational signed workloads against literal triangle totals, validates unique enumeration of all four cases, per-triangle occurrence bounds, strict times, signed cancellation, zero-weight/missing initial edges and zero edits. It also forces repeated hot matching edges interleaving cold edges of the same mutable path, and checks the dense complete-mutable adverse charge. Reference indexes use Python dictionaries and include debug-only literal enumeration; the mathematical bound applies to the algorithm above without debug checks. No Lean, wall-clock claim or publication-priority claim.
