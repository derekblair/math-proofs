# Critical-endpoint contraction in the strict-majority order

Let (p(b,a)=\Pr[b<a]) in a uniformly random linear extension of a finite poset. For incomparable (a,b), write (a\triangleleft b) when
`D(a) ⊆ D(b)` and `U(b) ⊆ U(a)`, with at least one strict inclusion, where the sets are the strict downsets and upsets. The weak version allows equality. In the same notation, ordered comparable elements also satisfy the same neighborhood inclusions.

**Theorem.** For an incomparable weak critical pair with x in the forward position and every third element z,
$
2p(y,x) \le p(z,x)+p(y,z).
$
It is strict if the critical pair is not twins and `{x,y,z}` is a poset antichain. Consequently, in a strict transitive majority order, **any** nonadjacent pair attaining the positive maximum reversal probability and any element between its endpoints form an antichain in the neighborhood-dominance order, not just in the original poset. In particular, dominance width two in a nonchain is sufficient for some adjacent pair to attain the exact global balance constant; this does not itself lower-bound that constant by one third.

## The exact swap-defect identity

For any incomparable endpoints (x,y), let (B_{yx}(z)) be the probability that the order has (y<x), (z) is not between them, and swapping their labels is illegal. Define (B_{xy}(z)) by reversing the endpoint order. Then
$
2p(y,x)-p(z,x)-p(y,z)=B_{yx}(z)-B_{xy}(z).
$
Indeed, among the six induced words on `x,z,y`, the middle cases cancel in the probability difference; the remaining positive mass is the two (y<x) exterior words, and the negative mass is the two (x<y) exterior words. Legal swaps give an involution pairing those exterior sets and preserve the position of (z). This also specifies the exact obstruction to shortening a noncritical pair via the average of the two shorter reversals.

If (D(x)\subseteq D(y)) and (U(y)\subseteq U(x)), then a swap with (y<x) can never be blocked: predecessors of (x) already precede (y), and successors of (y) already follow (x). Only those two types of constraints can fail when moving (x) earlier and (y) later. Thus (B_{yx}(z)=0). If a private predecessor (u\in D(y)\setminus D(x)) exists, it is incomparable to (x); otherwise either transitivity or the set difference is contradicted. Take an extension with (x<u<y) and with (z) outside the endpoints. If (u<z) in the poset choose (x<u<y<z); otherwise choose (z<x<u<y), which respects the induced order of these four labels. Any extension of an induced subposet extends to the whole poset: adding that total order to the restricted set cannot create a directed cycle, since an existing path between two marked labels is already seen by the induced order. Swapping (x,y) now violates (u<y). With a private successor of (x), the same argument in the dual poset supplies a blocked swap. This proves strictness. Twin labels can be interchanged everywhere, so their probability is exactly one half.

The same swap on an isolated pair (a,b) with the weak critical orientation shows (p(b,z)\le p(a,z)), or equivalently (p(z,a)\le p(z,b)): keep extensions with both labels before (z) and swap in those with (b<z<a). Images of the latter have (a<z<b). For a non-twin critical pair and an antichain `{a,b,z}`, the domination is strict: choose (a<z<b) and put a private predecessor or successor between (a,b), on the allowed side of (z); the inverse swap is then blocked. For a comparable pair (a< b), stochastic domination holds by event inclusion, and is strict if (z) is incomparable to both, since (a<z<b) extends.

## Consequence for a largest inversion

Suppose strict majority is the total order (L). For distinct labels define (a<_Q b) exactly by the two neighborhood inclusions, one strict. They compose, yield a strict partial order, and (Q) contains the original order. An inclusion pair in the reverse (L) direction would contradict strict majority (for an incomparable pair, the forward swap injects its reversed extensions into the forward ones). In (L), the balance constant is the largest reversal probability.

Let (x,z,y) occur in that order in (L), and suppose (p(y,x)>0) attains the global maximum. The endpoints are incomparable in the original poset. If (x<z) or (z<y) in the original order, the other pair among (x,z,y) must be incomparable (else (x<y)); extending (x<y<z) or (z<x<y), respectively, gives strict stochastic domination and a larger shorter reversal. Thus it is a poset antichain. If (x<_Q z) or (z<_Q y), strict stochastic domination again makes one shorter reversal larger. If (x<_Q y), strict endpoint contraction does the same. Therefore all three labels are (Q)-incomparable. If (Q) has width three, the entire open span of such a largest pair must form a chain in (Q); otherwise any incomparable two interior labels with (x,y) would give a four-element antichain. If (Q) has width at most two, no maximum-positive inversion can have an open span. The restriction concerns Q, not the width of the original poset: for example, the gap-w order on 1,…,2w, with i<j in P exactly when j−i≥w, has width w in P and a chain in Q.

## A width-three poset defeats unrestricted midpoint shortening

Use a backbone (A_1<\dots<A_{205}), and two separate chains (X_1<\dots<X_9) and (Y_1<\dots<Y_9). Add only the relations (A_{90}<X_1) and (Y_9<A_{116}) and take transitive closure. Mark (x=X_1,z=A_{103},y=Y_9). Exact total and reversal counts:

| Quantity | Extensions |
|---|---:|
| total (T) | 234905028726770229262050460 |
| (y<x) | 78383870920494319995202531 |
| (z<x) or (y<z), counted separately | 78255692320220674159960085 each |

Thus the marked outer pair is 1/3-balanced (reversal about 0.33368324), but **neither** shorter pair through the marked middle element is (each about 0.33313758). This disproves the rule “shorten a balanced pair through any chosen middle element,” even under a strict transitive majority. It does **not** show the absence of an adjacent balanced pair: other shorter choices are allowed. The DP verifies the total majority order by inserting each side label in its strict majority backbone gap, determining the gap by binary search of exact counts; the only cross-chain boundary comparisons required to check compatibility are (Y_8<X_1<Y_9<X_2). Each other cross-chain comparison follows by event inclusion. The gaps are, in chain order, `[98,109,121,134,146,159,172,184,196]` and `[9,21,33,46,59,71,84,96,107]`, with a gap indexed by the number of preceding backbone labels.

An independent formula for the total with (X) released by (A_s) is
$
N(s)=\sum_{j,i=0}^9 {s-1+j\choose j}{115-s+i+9-j\choose i}{115-s+9-j\choose 9-j}{98-i\choose 9-i}.
$
Before (A_s), interleave (j) Y's with (s-1) A's. Between (A_s) and (A_{116}), interleave (i) X's, the rest of the Y's, and (115-s) A's. Then interleave the remaining X's with the remaining 89 A's. So the total is (N(90)); (z<x) gives (N(103)); duality gives the other short count. For (y<x) all Y's precede all X's. If the final Y occupies slot (t\le115), its first eight chain mates occupy the slots `0…t` weakly increasingly. The nine X's occupy the slots `max(90,t)…205`. When the endpoints share a slot there is only one admissible order. The resulting count is `sum_{t=0}^{115} choose(t+8,8) choose(214-max(90,t),9)`.

## Verification and scope

- `node critical-endpoint-contraction.js`: independent BigInt ideal-path counts, strict majority compatibility, 56,880 interval-geometry checks, and literal enumeration of 7,996 small labelled input orders (301,728 weak inequalities and 82,030 strict antichain inequalities). This is not an exhaustive search of all naturally labelled posets above order five.
- `lean CriticalEndpointContraction.lean`: arithmetic of the exterior-switch inequality and optional overlap argument, and the exact binomial numerators and strict inequalities for the fixture. Both count and threshold theorems print no axioms. This does not formalize the combinatorial interpretation or the general swap proof end-to-end.
- For the overlap test, condition on all other coordinates in the order polytope. Critical endpoints have independent uniform conditional coordinates on `[a,b],[c,d]` with (a\le c,b\le d). If (h=b-c>0), their reversal is (h^2/(2(b-a)(d-c))). For a middle coordinate (t\in[c,b]) multiply the two tails' sum by the product of widths; the resulting value is ((b-t)(d-c)+(t-c)(b-a)\ge h^2). Outside the overlap one tail alone suffices. See [Stanley's Two Poset Polytopes](https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf) for the standard extension-simplex model. Background and different three-label distance-counting inequalities: [Brightwell–Felsner–Trotter](https://trotter.math.gatech.edu/papers/97.pdf) and [Aires–Chan–Pak–Panova, arXiv:2609.30888v2](https://arxiv.org/abs/2609.30888v2). No priority claim. The full conjecture and the adjacent-witness strengthening for unrestricted strict-majority posets remain open in this work.
