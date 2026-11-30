# Exact two-factor partitions and marked cycles in the square of a cycle

For n≥5, the simple graph obtained by adding all distance-two edges
to an n-cycle has exactly n unordered Hamilton decompositions if n
is even and n+1 if n is odd. Each decomposition is described below.
Moreover, any matching of up to three edges of either displayed
cycle belongs to a different Hamilton cycle with Hamilton complement.

The square of a cycle is a standard sparse-decomposition benchmark.
[Skupień's counting work](https://doi.org/10.1016/j.disc.2008.11.003)
already gives a formula for its ordinary Hamilton-cycle count and
uses squares in sparse-decomposition constructions. We use a
local-parity derivation, including explicit marks. No priority claim
is made for the formula.

## Classify every two-factor partition

All indices are modulo n. Let a_i join i to i+1 and b_i join i
to i+2. Treat the same symbols as red membership bits. Degree two
at each vertex says a_(i−1)+a_i+b_(i−2)+b_i=2, hence
a_i xor b_(i−1) xor b_i is constant c around the cycle.
Color exchange flips c, so select the orientation with c=0.

Then a_i=b_(i−1) xor b_i. At a vertex with middle bit b_(i−1)=1
the degree condition holds automatically. At a middle zero the
two neighboring bits must differ, hence every maximal zero run
has length exactly two. The complementary blue graph is the
ordinary nearest-neighbor cycle after swapping i+1 and i+2 for
each zero block beginning at i. In fact such a swap replaces
the local order (i,i+1,i+2,i+3) by (i,i+2,i+1,i+3), using
b_i,b_(i+1) and a_(i+1). Distinct swaps have disjoint interiors,
even if they share an outer boundary vertex, so blue is always
Hamilton.

In red, a gap halfway through each zero block is uncrossable:
after vertex i+1 the only three possible boundary-crossing edges
are a_(i+1), b_i and b_(i+1), all absent. Between consecutive
gaps the red graph contains every distance-two edge in the linear
interval and the two adjacent edges joining the first two and
the last two vertices. These two rails with end joins form one
cycle (including the three-vertex case). Thus if there are k≥1
zero blocks, red has exactly k components, whose vertex counts
are the cyclic distances between block starts. If there are no
blocks, red is the distance-two factor, with one component for
odd n and two for even n. Consequently the Hamilton decompositions
are exactly the n one-block choices and, at odd order, the no-block
choice.

This also recovers the ordinary Hamilton-cycle count: each two-factor
partition contributes its blue Hamilton cycle and contributes a red
one exactly when it is a Hamilton decomposition. The number of
k-block partitions for k≥1 is n/(n−2k) times binom(n−2k,k), by
distinguishing a start and composing the spacings, which are at
least three. Add 1 for the empty word and then add n+(n mod 2)
for the red Hamilton partners.

## Preserve any three disjoint marks

For a block starting at i, denote the near-neighbor cycle by Q_i
and the other cycle by T_i. The former replaces a_i,a_(i+2)
by b_i,b_(i+1); the latter does the opposite in the distance-two
factor. At odd order also allow the two unchanged pure factors.
The proof below is for n≥7; the literal replay covers n=5,6.
Fewer than three marks follow directly from Thomason's two-edge
parity (or give a second cycle without any marks).

- A triple consisting only of a edges forbids at most six indices
  of Q: each edge a_j forbids only j and j−2. Similarly a triple of
  b edges forbids at most six indices of T. At n≥8 there are at least
  two usable indices, so choose a different cycle. At n=7 the
  unchanged pure factor gives the same alternative when needed.
- In Q_i with only b_i marked among the b edges, take Q_(i−1).
  Its two omitted a edges both meet b_i, hence neither can be
  another mark in the matching. With only b_(i+1) take Q_(i+1)
  for the same reason.
- In Q_i with both b edges marked, the third mark is a_j.
  It can be preserved in T_j or T_(j−2). They cannot both omit
  one of the b marks: that would require both j and j−2 in
  {i−1,i,i+1}, forcing j=i+1, whose a edge meets both b marks.
- In T_i with exactly one a mark, take T_(i−2) when the mark is
  a_i and T_(i+2) when it is a_(i+2). Both b edges omitted by the
  alternate meet that marked a edge, so neither is prescribed.
- In T_i with both a edges marked and b_j as the third mark,
  Q_j and Q_(j−1) contain b_j. Only indices i−2,i,i+2 could
  omit one of the two a marks. No two of those indices are
  consecutive for n≥7, so at least one of these Q cycles works.

Each alternative is paired with its own Hamilton complement.
This proof and its exact model apply to the square family only.

## Verification

[Lean](SquareLocal.lean) checks the local degree-to-parity implication,
the degree validity truth table and color flip in the kernel with no
axioms. The global graph argument is written above. The independent
[replay](replay-square.py) literally enumerates cycles for orders 5–18,
compares every decomposition to the model, compares ordinary total
cycle counts, and checks 72,408 eligible marked triples. Neither
Sheehan's conjecture nor its unrestricted marked strengthening is
claimed.
