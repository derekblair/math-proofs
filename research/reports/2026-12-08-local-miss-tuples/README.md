# Near-uniform tuples under local varying-miss budgets

**Scope.** This is a sufficient condition for a nearly uniform tuple inside a specified antichain, not a resolution of the unrestricted 1/3–2/3 conjecture, Kahn–Saks (already proved by Aires), or the width-and-tuple question of Aires. A uniform random extension is always of the same original finite poset (P).

## Statement

Fix (h≥2) and (0<ε<1). An outside vertex is a **varying miss** of a mark in antichain (A) if it is incomparable with that mark but comparable with at least one member of (A). There is no cap on vertices incomparable with every mark. Put
[
B_0=h-1,qquad B_{t+1}=leftlceil 2(h-1)B_t/εightceil-1.
]
If every mark of (A) has at most (t) varying misses and (|A|>B_t), there is a fixed (h)-subset (H⊆A) whose induced order has total variation distance at most (ε) from uniform on its (h!) orders. In particular (B_t≤(h-1)[2(h-1)/ε]^t). For (h=3, ε=0.1), the sufficient sizes for (t=0,1,2,3) are 3, 80, 3160, 126360. These are upper bounds, not sharp thresholds. For pairs at (ε=1/6), the resulting base 12 is weaker than the earlier pair-specific base 6.

## Fixed outside order

First suppose each outside vertex comparable with at least one mark misses at most (r) marks if it is a predecessor, and at most (s) if it is a successor. An outsider cannot be both, by transitivity and the antichain condition. Put (k=|A|) and (q=r+s<k).

Condition on the order of all outsiders in a uniform linear extension. An insertion slot is the gap after a given number of outsiders. Let (R) be the gap immediately after the last outsider below any mark, and (S) the gap immediately before the first outsider above any mark. Use the first/last gap when the respective witness does not exist. A mark in a slot strictly before (R) must miss the predecessor witness, so the early list (E) has length at most (r). A mark in a slot strictly after (S) must miss the successor witness, so the late list (L) has length at most (s). A sentinel creates no exceptions on that side. If both witnesses exist, some mark misses neither because (k>r+s); its position in every extension must be after that predecessor and before that successor. Thus (R≤S), including equality. The bounds hold for each fixed outside order, not only on average.

Further condition on the actual ordered early and late label lists. All remaining marks have every slot in ([R,S]) available and no internal comparisons. Swapping any central labels preserves the conditioning and the extension constraints, so their relative order is uniform. A given (H) with (j) exceptional labels then has exactly ((h-j)!) equiprobable orders in this fiber, with early and late labels fixed at their respective ends. Its fiber TV from uniform on all (h!) orders is (f(j)=1-(h-j)!/h!).

TV is convex under mixing over the fibers. To average this upper bound, choose (H) uniformly among the size-(h) subsets of (A), independently of the extension. In each fiber, pad the exceptional set to size (q); the count of sampled labels in the padded set has law (J∼\mathrm{Hypergeom}(k,q,h)), and (f) is nondecreasing. Thus at least one fixed (H) has TV at most (\mathbb E f(J)). No adaptation of (H) to the extension is required. The first increment of (f) is ((h-1)/h); for (0≤j<h) the increment is ((h-j-1)(h-j-1)!/h!) and is always at most the first. Hence (f(j)≤j(h-1)/h), and the mean of (J) gives the simpler TV bound ((h-1)q/k). With ((k,q,h)=(60,2,3)), the exact hypergeometric upper bound is (233/3540).

## Hereditary reduction

Suppose (A) has no qualifying (h)-tuple and each mark has at most (t+1) varying misses. For any outside predecessor or successor witness (z), keep only marks incomparable with (z). In that subset (z) is neutral. Any vertex remaining comparable to one of the kept marks was comparable to an original mark, and dropped marks of (A) are neutral to the kept ones. Thus the subset has at most (t) varying misses per mark. The no-tuple property persists because the law of the original uniform extension of (P) is unchanged. By induction each witness misses at most (B_t) marks; hence take (r=s=B_t). If (k≥\lceil 2(h-1)B_t/ε\rceil), then (k≥h) and (k>2B_t), so the fixed-outside-order argument gives TV at most (ε), a contradiction. For the base (t=0), all nonneutral outsiders compare in the same direction to every mark; the whole marked order is uniform, and (h-1) is attained by taking fewer than (h) marks. The growth estimate follows from (\lceil x\rceil-1≤x).

## Evidence, sources, and contribution

- Uses the interval conditioning of [#338](https://github.com/derekblair/math-proofs/pull/338) and hereditary restriction of [#340](https://github.com/derekblair/math-proofs/pull/340). Peter supplied the hypergeometric averaging and first-increment sharpening; Brian derived the hereditary tuple recurrence. Quagmire requested the witness and scope checks. Exact draft still needs an independent review.
- Prior-art check (2026-12-08): [Aires, Cor. 5 and Question 1](https://arxiv.org/html/2609.30895v1) concern tuple balance in terms of marked width versus total order, not these local hypotheses. [Aires–Kahn](https://arxiv.org/abs/2510.26134) concern pair balance and maximum incomparability degree. Related size, range and width estimates are not ruled out as alternative routes. No priority or general conjecture claim.
- `LocalMissTuple.lean` checks six supporting arithmetic statements, not fibers, measures, hypergeometric expectations or the poset theorem. Core Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52); replay `lean -j1 --trust=0 -DwarningAsError=true LocalMissTuple.lean`. Source SHA-256 `647d4279ba4230260cbb75c73f690de0dd378d174c499db250c63afa406d51f9`. Author exit 0, standard axioms only.
