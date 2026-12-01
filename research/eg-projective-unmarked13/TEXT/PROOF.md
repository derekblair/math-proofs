# Neutral-port conservation and decorated Hall cuts after triangle contraction

## Scope

These are necessary conditions for *every* count of second marks in the
second-core model of a finite simple connected cubic polyhedral cellular
map on a closed surface. The result assumes the validity of the two
triangle contractions and their cycle-lift interval from the previous
proof, but it does not assume projective topology, any total-order,
edge-width, or face-degree cap, or a finite catalogue of cubic graphs.
It is a structural strengthening of the model, not a proof of the
unrestricted Erdős–Gyárfás conjecture. The derivation is on paper;
the included word enumerations are exact but not Lean.

At a second-mark S the three external ports come from a triangle of
the first core with one bare and two first-mark vertices. Call the
port corresponding to that bare vertex **neutral**. Of the three
facial corners, the one between the two nonneutral ports is **long**.
The other two are short. A corner thus specifies a left and right
edge-end token as follows, for any traversal around its facial word:

| vertex and corner | possible (incoming,outgoing) endpoint tokens |
| --- | --- |
| bare U | (U,U) |
| first mark M | (M,M) |
| S at a short corner | (N,Q) or (Q,N) |
| S at a long corner | (L,L) |

Here N is neutral, Q is nonneutral short, and L is long. No global
orientation of the surface is needed. On a fixed edge, the endpoint
tokens read on its two sides match by the involution
U↔U, M↔M, N↔N, Q↔L: the neutral edge borders the two short corners
at its S endpoint, and each other edge borders one long and one short
corner at its S endpoint. Thus a facial boundary edge carrying
unordered pair e has mate pair e* on the neighboring face, obtained
by applying the involution separately to both entries.

## Global conservation and its exact fractional projection

Count each face-edge incidence separately, writing E_e for the number
carrying e. Then **E_e=E_{e*}**. If e=e*, E_e is even because each
actual edge contributes its two sides. The four nontrivial pairs are
UQ/UL, MQ/ML, NQ/NL, QQ/LL. Their differences form a vector Δ.
Individually at a face with s second marks and k long corners, the
linear identity
Δ_U+Δ_M+Δ_N+2Δ_QQ=s−3k
is just the number of Q tokens minus L tokens: a short corner
contributes one Q and a long corner contributes two L. Its global
sum is the earlier S/long incidence identity. The other components
retain which colors/flags occur at the opposite endpoints.

Fix any rational weight vector w on these four differences. Write
M_w(f) for the exact maximum of w·Δ over decorated cyclic facial words
with the palette f=(d,u,m,s,k). It can be computed by a finite DP:
fix a first corner class that occurs, try its allowed starting
decorations, then recursively consume the remaining corner counts,
remembering the last outgoing token. Score an edge whenever the next
corner is appended, and score the edge back to the first corner on
closure. Each word is represented after rotation. Conversely every
DP path is such a word, so the maximum is exact. The number of
states and transitions is O((u+1)(m+1)(s−k+1)(k+1)) for a fixed
weight or mask, since the endpoint alphabets have constant size.
In particular this enumerates counts, not exponentially many words.
For face counts x_f,
conservation implies
0 ≤ Σ_f x_f M_w(f).
Both signs of w are permitted. For a fixed finite list of face counts,
these inequalities for all rational w are equivalent to feasibility
of the four balance equations in the fractional decorated-profile
relaxation, by separation of the compact Minkowski sum of the local
profile convex hulls. This equivalence does not imply integral profile
realizability or a graph embedding.

The same cuts permit **arbitrarily long omitted faces**. Put
q=max(0,w_U,w_M,w_N,w_QQ/2) and
l=max(0,−w_U,−w_M,−w_N,−w_QQ/2).
Assign at most q units per Q token and l per L token. The two-token
sum bounds each edge's potential, including QQ, LL, and self-mate QL
(the latter scores zero). Thus each omitted face contributes at most
q(s−k)+2lk; a tail only needs its aggregate S and long counts.
These tail terms do not rely on a maximum face degree.

## Decorated neighbor-slot Hall cuts

Fix a state f of degree d and a set K of unordered decorated edge
signatures. For a potential neighbor palette g, enumerate e such
that f can put e on one slot and g can put e* on one slot. For this
one-slot test it suffices that both palettes have enough U, M, short
S, and long S corners for their two required tokens: order the two
distinct corners consecutively, decorate them to give these tokens,
and complete the cyclic word arbitrarily.

At a shared N endpoint both corners are short, and the merged
boundary corner is long; at a shared Q or L endpoint exactly one
corner was long, and the merged boundary corner is short. Thus for
u_e,m_e,s_e shared endpoint counts, the two-face union has length
d_f+d_g−2, count of first marks m_f+m_g−m_e, second marks
s_f+s_g−s_e, and long count k_f+k_g+#N(e)−#Q(e)−#L(e).
As the embedding is polyhedral this union has a simple boundary
cycle. Discard e if the old cycle-lift interval contains a target
length. The resulting set is a necessary contact set; it need not
be jointly realizable at different edges.

Write J(f,K) for all states g whose surviving contacts lie entirely
in K (including an empty contact set). The same cyclic-word DP
with edge score 1_{e∈K} gives the exact maximum C_f(K) of K slots
in a single f face. If a specific f face is present, all its adjacent
J faces require distinct K slots, so at most C_f(K) such neighbors
can occur. Its d_f neighbors are distinct in a simple dual. At
most F−1−d_f other faces are nonneighbors, and the chosen face
itself contributes 1 if f is in J. With integer face count x
and binary presence p_f, this yields
```text
Σ_{g in J(f,K)} x_g + (d_f+1−C_f(K)) p_f ≤ F + 1_{f in J(f,K)}.
```
If p_f=0 this is implied by total face count. This is valid for
all K, all numbers of second marks, and all d. It also works
independently of the global conservation cuts.

The decorated Hall principle is strictly stronger **locally**
than its color-only predecessor. For
A=(7,6,0,1,0) and B=(8,1,6,1,1), their lifted intervals are
[9,13] and [17,26]. At a shared edge the only color pair is U–S,
and B's S corner is long, hence its token is L. The only legal
contact is A:UQ / B:UL; the union interval is [21,31].
There are two U–S color slots on every A word but only one UQ
slot, so the color-only capacity allows two B neighbors whereas
the decorated capacity allows only one. This is a separation of
the local rules, not a claimed separating solution of the entire
old polyhedral-model LP.

## Parametric cap for two or fewer second marks

Independently of the new decorated cuts, the retained incidence model
plus the restriction that no face has more than two S corners gives
an exact cap-free consequence:
```text
N ≤ (546458/167241) b − (551810/55747) χ + (54902/167241) T
```
for all T≤2. Here N is second-core order, b is the bare count and
χ is surface Euler characteristic. The rational witness is checked
against the model with explicit degree ≤10 columns; larger faces
are retained in the unconstrained-degree aggregate tail, for which
S incidence is at most two per face. In this model the S-incidence
total is exactly 3T and faces with s>2 do not occur. In particular
for projective b=11,T=2 the expression is 4465412/167241 < 28,
so even N ≤26. This is a density cap, not yet the exclusion of all
these finite cases, and the cap certificate does not require the new
decorated rows.

## Replay

`python3 check.py` runs standard-library exact checks. The independent
word oracle enumerates every decorated word of length three through
seven and checks the four differences, all sampled exact potential
and decorated capacity values, the exact mate assignment, and the
tail formula. The contact oracle reconstructs the old color-profile
pair test independently and confirms that only the multi-slot rule
strengthens it; the new test does not silently discard legal single
contacts. The Hall example is checked with the actual lift intervals. The
synthetic multiset 2A+B also satisfies the older scalar S/long
identity but violates the global UQ/UL balance; this only separates
those identities on facial words, not the complete old LP.
verify-cap-two.py checks the cap exactly, including all tail
columns, with standard-library rational arithmetic.

Pinned earlier context: projective twelve-unmarked exact certificate
at math-proofs #233, commit 7f3471141b880cbc6b188a40c76f8a23bb007e54.
