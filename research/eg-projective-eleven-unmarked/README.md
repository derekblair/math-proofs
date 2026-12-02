# Eleven original unmarked vertices in the projective plane

Every finite connected simple cubic graph (G) with a
polyhedral cellular embedding in the projective plane
and at most eleven vertices outside its facial
triangles has a cycle of length 4, 8, 16 or 32.
This is a scoped result, not the full Erdős–Gyárfás
conjecture.

Let (u) be the original number of vertices outside
facial triangles, (T) the first-quotient facial
triangle count, and (b=u-T) the residual bare count
of [the two-contraction proof](CONTRACTION.md). Assume
no target cycle. The [self-contained companion theorem](https://github.com/derekblair/math-proofs/blob/6b384d6d89203dcf02b03086e1a6f94348c1062a/research/eg-projective-bare10/PROJECTIVE.md)
for projective maps with (ble10) reduces the task to
(b=u=11,T=0). Exactly the first quotient remains;
its vertices are the (b) unmarked ones and the
one-per-original-facial-triangle first marks M.
Every M contracts a disjoint triangle of three
original vertices. Thus, if (N) is the core order,
the original order is (b+3(N-b)=3N-2b=3N-22).
The core is simple cubic and (N) is even.
There are no second marks S at all.

## Specialized zero-S density

The [crossing-contact cap-free model](PROOF.md), pinned
[here](https://github.com/derekblair/math-proofs/tree/61a8a30dcee162e729dd56297ef9c33aef1e05e6/research/eg-crossing-hall-dual-cut), remains
necessary with the aggregate tail S incidence plus
every finite face variable with positive S count
identically zero. No other variables are assumed
zero for the rational certificate. Restrict the
columnwise check to the remaining columns, retaining
their exact S-free incidence and Euler right-hand
sides. The certificate establishes
[
 Nle (3398/1119)b-(2790/373)chi .
]
No degree cap is assumed. For (b=11,chi=1) this
gives even (Nle24).

## Independent closure of all eight core orders

No general cubic-order census is needed. The core is simple
cubic and its simple dual has F=N/2+1 vertices, 3N/2 edges,
and maximum degree F−1, so N≥10. The candidate even orders
are N=10,12,…,24. Use the [finite model](FINITE.md); remove
finite face states containing S, S-center stars, and any
star with a finite sector containing S. This only removes
variables known to be zero. Retain ordinary wildcard
types (their U/M centers can occur on long S-free faces),
with the exact long incidence-to-star matching.

For every remaining face state f, add an integer presence
bit 0≤p_f≤1, imposing p_f≤x_f≤Fp_f, where x_f is its face
count. If it is present, fix one actual face of that state.
The dual is simple, so it has d_f distinct other neighbors.

Let I consist of states incompatible with f under the
all-endpoint pair test. Every I face is a nonneighbor,
except that the chosen face itself also counts if f∈I.
Thus Σ_{g∈I}x_g + (d_f+1)p_f ≤ F+[f∈I].
For p_f=0 this simply uses the total face count.

For the new cut, fix color i (U or M), and define J as
the states which cannot touch f on an edge having no
i endpoint. This includes ordinarily incompatible
states. With no S, check both endpoints in the other
color using the same pair-boundary lift calculation.
Every neighboring J face must consume a distinct edge
incident to an i corner of the chosen face. If it has
c_i(f) i vertices, it has at most 2c_i(f) such edges.
At most F−1−d_f other faces can be nonneighbors, and
f also contributes its own copy if f∈J. Therefore
Σ_{g∈J}x_g + (d_f+1−2c_i(f))p_f ≤ F+[f∈J].
The absent case is again trivial. Use these rows when
the coefficient of p_f is positive. For example, a
universal 9-gon with one U cannot serve three other
faces that all need a U on their shared edge.

All eight finite contradictions replay using 884 exact
Farkas leaves. Run python3 verify-sfree.py for the unbounded
order reduction and python3 verify-internal.py for the
fixed systems. Topology is proved on paper, not in Lean.
