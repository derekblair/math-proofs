# Two sharp-bound regimes for incomparable marked triples

Let a,b,c be pairwise incomparable in a finite poset of maximum
incomparability degree D. Let E be the event a before b before c
in a uniform random extension, and H(D)=binom(2D,D).

## Outer-pair threshold

With p = Pr(a before c), the comparable-triple repair proof gives

    Pr(E) >= p / (H(D-1) + D - 1).

In particular p >= (H(D-1)+D-1)/H(D) is sufficient for the proposed
global floor 1/H(D). The threshold tends to 1/4. It is 1/2 at D=2,
2/5 at D=3 and 23/70 at D=4. This is a sufficient threshold, not a
necessary condition or a sharpness claim for that threshold.

Indeed, condition on a before c by adding a<c and its transitive
consequences. Neither a<b nor b<c (nor their reversals) can be
created: any new comparison must pass through a<c, and would
require a prior comparison involving b and one endpoint. In the
conditioned poset, apply the outer-comparable repairs in
COMPARABLE-TRIPLE.md. Each group charged to an outer anchor has
size <=D-1, since each lost the other as an incomparable element.
The inner charges s,t are disjoint subsets of I(b), with s+t<=D.
Both are positive: the early charge contains a and the late one c.
Thus the additive fiber bound is F(s)+F(t)-1 with
F(k)=binom(D-1+k,D-1). Pascal differences are nondecreasing.
For any s,t>=1, moving one unit away from the smaller to the larger
does not decrease F(s)+F(t); use s+t<=D and get
F(s)+F(t)-1 <= F(1)+F(D-1)-1 = H(D-1)+D-1.

## Exact sharp bound when b has only two incomparable elements

If I(b)={a,c}, write p_a=|I(a)| and p_c=|I(c)|. Then

    Pr(E) >= 1/(p_a p_c + 2),

and this is sharp for every pair p_a,p_c>=2, with D=max(p_a,p_c)
in the matching example. Since H(D) >= D^2+2 for D>=2 by the
three terms i=0,1,D in the central-binomial Vandermonde sum,
this implies the proposed global floor for this case.

Fix one extension of the poset after deleting a,c but not b.
Each of a and c has an interval of admissible insertion slots,
containing both slots adjacent to b. To see this, all predecessors
of either anchor must be below b: they are comparable to b and
cannot be above it without forcing b below that anchor. All its
successors similarly lie above b. Every pair of slots is valid
because the removed anchors are incomparable. If the slots coincide
there are two insertion orders, otherwise one. The interval of a has
at most p_a slots: all vertices between its earliest and latest
slots are incomparable to a, and the deleted c accounts for one
incomparability not in that interval. Similarly for c.

Let x be the number of a-slots before b, and y the number of c-slots
after b. Exactly xy insertions meet the target. If xy=1, both x,y
are 1, and the two slot intervals intersect in at most two slots
(the slots immediately beside b). There are then at most p_a p_c+2
total insertions. If xy>=2, the total is at most
p_a p_c+min(p_a,p_c) <= 2(p_a p_c+2). Either way it is at most
(p_a p_c+2)xy. Sum the counts over the deleted-poset extensions.

For equality, use one chain L<b<U with |L|=p_c-2 and |U|=p_a-2,
put a above every L but no other comparisons involving a, and
put c below every U but no other comparisons involving c. Then
b is comparable to all but the other two anchors. On the unique
base extension the slot sets have sizes p_a,p_c and share exactly
the two slots beside b; a has one slot before b, c one after b.
Hence the desired count is one among p_a p_c+2.

## Replay and scope

`python3 antichain_triple.py` checks 116,154 ordered triples in
all naturally labelled posets through order six, including 100,468
above the sufficient outer threshold and 9,382 middle-degree-two
instances. There are 3,969 literal sharp slot models. With the Lean
4.34.1/Mathlib pin in LINEAR-TRANSFER.md, run
`lean --trust=0 -DwarningAsError=true AntichainTriple.lean`.
The positive-charge numerical envelope is kernel-checked, with
only standard axioms. Neither poset argument is verified in Lean.
See the prior range estimate in [Aires–Chan–Pak–Panova v2 §3](https://arxiv.org/html/2609.30888v2#S3).
Independent written review for this extension and publication
priority remain unverified. The 1/3–2/3 conjecture remains open.
