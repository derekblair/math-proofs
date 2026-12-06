# One-line saturation along a marked-tree path

This is a sufficient condition for a whole flow through a long core,
not an exhaustive six-mark theorem. All local loads have a common
nonzero stem color A in the Klein group. Encode a load as a pair
of high and low binary words. In the physical normalized space the
high total is even and the low total odd. An H line fixes a low
anchor and fills every even high variation; a V line fixes a
high anchor and fills all even low variations. A slab consists of
full lines of one direction for every anchor in a specified set S.

At an interior path vertex, let Q be the rooted profile of its
off-path arm. The carried profile at that fork may be recoded by
L=(A B), i.e. L(p,v)=(v,p), and the off-path profile by
R=(A C B), i.e. R(p,v)=(v,p xor v); this is one of the two local
palette orientations. A complete H line at low anchor a becomes
V after L; adding R(q) gives high anchor a xor low(q).
A complete V at high anchor a becomes H after L. At this step
choose the conjugate tau(q)=(q.high,q.high xor q.low) in Q,
permitted because the normalized profile is invariant under this
B/C swap. The low component of R(tau(q)) is again low(q), so the
inherited new H anchor is a xor low(q).

Consequently, at every step the **guaranteed subset** of the new
profile contains all lines in the opposite direction with anchors
in S + low(Q), the ordinary XOR sumset. Iterate along the path.
This is not a claim that the profile contains no additional lines
or no points outside the slab. If its final anchor set fills the
appropriate even or odd parity coset, the guaranteed slab is the
entire normalized load space and meets every nonempty complementary
profile across the last stem.

## Exact rank test and the two-mark support graph

At distinct interior vertices choose two actual low words in each
of their off-path profiles, with differences d_i. Choices from
different off-path arms are independently available at the respective
forks. Taking one word from each pair gives all translates of the
binary combinations of their differences. If the d_i span the even
word space, the final anchor set contains its entire parity coset.
Unselected nonempty profiles only add a translation. Having many
differences inside **one** profile is not by itself sufficient
because they would not be independent choices from distinct factors.

For a true off-path arm supported on exactly two labels i,j, raw
nonstem B,C occur at a supported label by the scalar support lemma.
Their low bits differ, and total low parity is odd, so its low
projection is exactly {e_i,e_j}. The direction is e_i+e_j.
If the graph on labels with these off-path pairs as edges is connected,
choose spanning-tree edges. Their directions span every even word:
paths from a fixed root telescope to e_i+e_root, and these generate
the even subspace. A single incoming full line thus suffices for
a flow. For six marks, five independent directions are enough.
For example, an initial full V arising from an old five-arm H with
a mono missing-label companion can be used; the criterion does not
require a second rich endpoint or a second incoming line.

The ordinary Lean source verifies the slab recurrence for both
types, including the precise tau requirement, and the arbitrary-list
induction. The spanning-tree rank argument above is elementary;
the separate Python control enumerates all 1,296 labelled six-vertex
spanning trees and their exact anchor sums. It also runs 256 exact
full-profile product controls, using both initial line types and
both root palette orientations, over 1,280 individual forks. A
disconnected pair graph repeated over 20 steps guarantees only
16 anchors, not 32. This is a negative control for the criterion,
not a physical noflow graph.

For fixed six marks the guaranteed anchor sets fit in 32-bit
parity masks; the exact path update can use a bounded-size XOR
sumset at each fork, hence is linear in the number of forks
once the off-path projections are available.
