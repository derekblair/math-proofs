# Exactly five terminal lengths: at least one positive even deficit

As in the preceding [generic half-size theorem](../erdos-gyarfas-five-all-halfsize/README.md),
let N be the least Erdős–Gyárfás counterexample order, and H
a connected, simple, dyadic-free two-pole of order h with 2h≤N.
Suppose the actual simple terminal path-length set S has exactly
five elements. Write L=max S and Δ={L−s : s∈S, s<L}.
We consider Δ consisting entirely of odd numbers. The old hypotheses
give terminal nonadjacency, biconnectivity, connectedness after
both terminals are deleted, and at most one saturated two-contact
outside component. None of these statements assumes that the original
exact-four proof applies at spectrum size five: they transfer by the
strict midpoint comparison on every proper inner pole (see
[the exactly-five transfer](../erdos-gyarfas-five-all-halfsize/EXACT_FIVE_TRANSFER.md)).

## Arithmetic and one-gap geometry

Write D={4,8,16,…}. The smaller graph repairs give that S, S+1,
and 2S+1 each hit D. If L is odd and the four shorter lengths
are even, the S+1 hit must be L+1. A hit in 2S+1 must be
L+a+1 for one of the even a<L; this is strictly between L+1
and 2(L+1), a contradiction. Thus L is even. The S hit means
L∈D, and a 2S+1 hit must be L+a+1 with odd a<L. The sole
power it can equal is 2L, hence a=L−1. Furthermore, in this
case S+2 necessarily misses D, since the only even length
in S is L, and L+2 is not a power. This **analytically**
excludes the odd-deficit chamber whenever 2h+1<N.

Fix a longest terminal route P. All chords and one chosen power
ear from each outside component belong to the strict deficit
set Δ. No two of their span intervals can have disjoint *open*
interiors, for their independently composable shortages would
sum to a positive even deficit. One open gap stabs the whole
family. For one deficit δ, there is at most one chord, and at
most two selected power ears: nested equal-deficit power ears
give a dyadic cycle, and the crossing route for two equal-deficit
power ears must have deficit zero (the only even available).
Relative to the first right endpoint b, every later start c then
satisfies b−c=δ, permitting at most one more interval. The
same parity argument gives the chord cap because a separation
of one makes C4 and every larger overlapping separation gives
a positive even deficit.

An outside component has at most four distinct P contacts.
Indeed fix one inside neighbor per contact and a tree preserving
the selected power ear. The pair deficit d(i,j) is in {0}∪Δ,
satisfies d(i,k)≥d(i,j)+d(j,k)+2 for increasing triples, and
has additive parity. For any four consecutive contacts, writing
(a,b,c) for the three adjacent deficits, the two rank-two and
the rank-three deficits must be positive odd. Thus a+b,b+c,
and a+b+c are odd, forcing a=c=0 and b odd. Five contacts
would impose inconsistent requirements on the middle adjacent
deficits from the first and last four. This arrives at four
contacts without applying the four-spectrum rank table.

Each vertex of P needs an extra incidence, so there are at most
4×(2+2×4)=40 covered vertices, giving L≤39. Since L is a power
and four smaller distinct odd lengths ≥3 are required, L∈{16,32}.
The exact domain has 20 and 364 profiles, respectively. The
independent arithmetic replay checks the domain by enumerating
all 2≤s<L≤39 and testing just the three sum conditions and
odd-deficit property.

## Exact cover

The attached replay adapts the already published weighted cover
checker without changing its branching, cycle/path conditions,
two-contact saturation or geometry. Its only structural change is
the four-contact matrix generator: over {0}∪Δ, enumerate the six
deficits satisfying the four increasing-triple inequalities and
parity. This is a necessary super-domain, validated independently
against the explicit Cartesian product. Four-leaf tree reconstruction,
including zero stems and coincident inside attachments, is unchanged.
Passing all gaps in one reflection half to the checker enforces
one shared open gap, not merely a contact-specific gap.

The result excludes only the all-odd-positive-deficit chamber of
exactly-five spectra. This is computer-assisted except for the
strict midpoint-budget exclusion noted above. The exact-five
problem and the original conjecture remain open; no Lean receipt
is claimed.

Cold replay with Python 3 and C++20:

```sh
sha256sum -c SOURCE.sha256
bash replay.sh 4
```

The exact search excludes all 384 profiles in 110,087 states;
the pure Python path recursion independently agrees with the
native kernel on six selected full-profile controls. The
[five-contact rank guide](RANK_FIVE.md) additionally characterizes
the only possible abstract parity-rank matrices when some
positive deficits are even. Those later chambers are not closed.
