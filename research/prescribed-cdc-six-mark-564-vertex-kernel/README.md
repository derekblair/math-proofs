# Cherry connectivity bounds the robust six-mark kernel by 564 vertices

This sharpens the earlier conditional 828-vertex bound for a robust
six-mark zero-flow obstruction. The argument uses the earlier exact
monochromatic-contraction and same-pair repair, the at-most-ten mixed
cherry reduction, the 70-protected-position cut certificate, and the
three-anchor shortening theorem. It does not classify or search the
resulting candidate space.

## A tighter protection bound from the actual cherry graph

Use a monochromatic-cherry-free no-flow representative. Let H be
the graph on the six marks with one edge for each literal mixed
cherry. Earlier two-same-pair repair rules out duplicate edges in
a robust no-flow instance. Thus H is simple; its edge count m lies
between 2 and 10. The lower bound follows because the interior
tree has at least two vertices (six marked vertices, each of
quotient degree at least four), and so has at least two leaves
and therefore two literal cherries. For each mark t let d(t)
be its degree in H and c(t) its number of selected shaft pendants
in the inclusion-minimal certificate. That certificate keeps all
interior edges and all literal cherry pendants. Its global selected
pendant count is at most 70 by the earlier theorem.

Every selected optional edge at t crosses a canonical size-four
t-u mark cut for at least one u≠t, by the earlier minimum-cut
charging argument: take a witnessing size-four cut after testing
that edge's deletion, then intersect all four-cuts separating
this ordered pair with t on the common side. This stays a marked
cut of size four by submodularity and still separates the edge's
unmarked endpoint from t.

For any fixed mark partition in that cut, each signature edge
crossing the partition gives a distinct mandatory crossing:
its two cherry pendant endpoints have different sides, so
exactly one pendant edge crosses regardless of the side of the
cherry centre. Their number is at least λ_H(t,u), the pair
minimum cut in H. Also, if c(t)+d(t)>4, then a charging cut must
cross at least one *interior* edge. Otherwise all interior vertices
lie together, on the side opposite t because a chosen t edge
crosses; then all c(t) chosen and all d(t) mandatory t-pendants
cross, contradicting cut size four. These interior edges are
distinct from the mandatory and chosen pendants.

First, if c(t)>4−d(t), the individual canonical cut for
(t,u) charges at most max(0,3−λ_H(t,u)) chosen t-pendants. If
none can be charged there it contributes zero. Intersection need not preserve the originally witnessing marked
partition, but the lower bound λ_H(t,u) applies to every such
partition and thus also the canonical intersection.


The contribution of an entire component C of H not containing t
can be bounded more tightly. If any of its canonical cuts
charges three chosen t-pendants, that four-cut has exactly one
interior crossing and no crossing cherry pendant. Its mark
partition therefore cannot split an H component. In particular
it separates t from ALL v in C. The smallest four-cut for each
such (t,v) is contained in its t-side, so each of those canonical
cuts charges the same three pendants, and cannot charge a fourth
since it must also cross the interior. Thus their combined
contribution is just three. If none of those cuts charges
three, their combined contribution is at most 2|C|. In either
case a non-singleton component contributes at most 2|C|, and
a singleton contributes at most three. These are union bounds
on the charged edges and do not assume unique assignments.
If the pair is connected the previous local bound applies.
Consequently
    c(t) ≤ max(4−d(t), Σ_{u≠t} z(t,u)),
where z(t,u)=max(0,3−λ_H(t,u)) if λ_H(t,u)>0, and it is 2
or 3 if λ_H(t,u)=0 according as d(u)>0 or d(u)=0 respectively.
The sum is nonnegative, so the first term may be negative.

## Finite scope and counting

Let B be the sum of those six bounds clipped at the prior 70.
There are s=2m−3 shafts and 2m−2 junctions. After exact
shortening by the earlier three-anchor theorem, the shaft
count is at most 14Q+2R+9s, where 4Q+R≤B and Q sums the
floor quotients of protected positions divided by four on
each shaft. Hence
    14Q+2R+9s ≤ 6 floor(B/4) + 2B + 9s.
Here one shaft is allowed to carry arbitrarily many blocks,
and we do NOT require Q≤s.

Enumerate all 30,811 labelled simple H with m between 2 and 10.
The Python code counts each of the 31 nontrivial marked cuts
in H; the C++ code instead computes all pair connectivities
up to three via residual augmenting paths. Both reproduce
the complete per-signature B and physical count and compare
line for line; CENSUS.log gives the maxima by the number of
cherries. The worst is for m=5, B=60, s=7, giving 63+90+120 =
273 shaft vertices and 8 junctions, or **564** physical vertices.
For m=10 the same proof gives at most 516 vertices. This does
not say that the maximum is attained by any robust flow
obstruction.

Run `LEAN=/path/to/lean bash replay.sh`. Lean checks local cut
charge, count inequalities and arithmetic, not the finite
graph census or the physical reduction end to end. Neither
existence nor nonexistence is claimed.
