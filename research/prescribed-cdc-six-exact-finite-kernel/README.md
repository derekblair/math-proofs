# Exact corridor pumping and a finite six-mark counterexample kernel

This concerns the abstract quotient of a finite trivalent tree by
identifying equal leaf marks. Robust means that every nontrivial
cut of the marks has edge size at least four. Noflow means no
nowhere-zero Klein four-group flow. We use two earlier results:
robust quotients with at most five marks have a flow, and the
six-mark seedless branching theorem bounds the suppressed common
label-Steiner core of a noflow at 30 branch vertices, 32 leaves,
and 61 edges. We do not assert that a six-mark noflow exists.

**If a robust six-mark noflow exists, one exists on a marked tree
with at most 72,654 · 2^360 − 2 vertices, less than 2^377.**
In an order-minimal counterexample the original, unsuppressed core
has at most 72,652 vertices, with at most 1,190 degree-two interior
vertices per corridor. Every attached exterior arm has rooted
height at most 359, measured in fork steps from a leaf. The bound
is finite rather than practical for brute force.

## Exact rooted state and nested replacement

Before any terminals are matched, a rooted tree profile F records
all achievable normalized mark loads when its stem carries
A=(0,1) in the Klein group. Store the actual support. For each of
the 31 nontrivial marker cuts, represented by a mask not containing
one distinguished mark, store a pair (c0,c1). Its coordinates
are the minimum numbers of tree edges cut when the vertex just
outside the stem is fixed to side 0 or 1, respectively, with the
stem edge included in the count. Clip each coordinate at four.
Every actual occurrence of a mark must take its prescribed cut side.

A fork with carried pair c and off-arm pair s updates these two
numbers by

    c'_0 = min(4, c0+s0, 1+c1+s1)
    c'_1 = min(4, c1+s1, 1+c0+s0).

Indeed, choose the fork vertex on side 0 or 1 and count the stem
exactly once. The same recurrence is valid on already clipped
inputs: all summands are nonnegative and the output is clipped.
Complementing the marker mask swaps the two coordinates. Each
pair has |c0−c1|≤1, since changing only the fixed external vertex
can change the cost of at most its one stem. Thus the update
is coordinatewise nondecreasing along the carried path.

Both the exact profiles and all these paired minima compose at
every ancestor. Equal rooted states at nested subtrees therefore
allow replacing the larger by the smaller and reconnecting the
stem. Physically the old outside remains unchanged. At the last
stem, equal profiles have identical exact flow compatibility, not
merely the same current yes/no result. A full marker cut is the
minimum of the sums of the two same-side boundary entries of
the complementary branches (equivalently subdivide the last
stem by a virtual vertex and minimize its side). Thus all global
clipped marker cuts agree, preserving robustness. Equal support
preserves the presence of all original mark labels. A nontrivial
such replacement is impossible in a minimum-order robust noflow.

We can use exact support from the profile itself: a mark absent
from the subtree has its coordinate identically zero. If the
subtree is monochromatic, the sole supported mark has load A.
Otherwise a supported mark has possible scalar colours B and C,
by the rooted scalar support lemma. So the union of nonzero
profile-coordinate positions equals the actual support.

## What happens at one fork

Use high and low words with high total even and low total odd
at the normalized stem. Write L=(A B), R=(A C B), and
tau=(B C). The exact output contains L(F)+R(q) for every chosen
q of the off-arm profile Q, because this is one of the two
child colour orientations. Each such translate has |F| points,
so profile cardinality never decreases. If it does not increase,
the output F' is exactly every one of those translates.

A pure pair period means both translations by A and by B on the
same even defect e_i+e_j preserve the profile. No oriented rooted
arm of a robust six-mark noflow can have such a period: merge
marks i,j, preserving robustness because a merged cut only uses
original cuts keeping i,j together. Obtain a flow in the
five-mark quotient. Normalize the chosen stem, lift each rooted
branch colouring, and the remaining mismatch lies in exactly
that two-dimensional pair space. The period fixes the mismatch
by one profile translation. This contradicts noflow. The argument
does not assume ability to pin a demand in the five-mark theorem.

For an equal-size fork, q and tau(q) give two translates of
the same set. Their difference in the R recoding is a diagonal
C shift on the original high word p of q. Thus every such shift
is a period of F'. The tau-invariance of F' gives the matching
B shift, and adding the two gives the A shift. The possible
high words span the even space on Q's support: any proper
nonempty submask can be compressed to a two-group scalar
projection, where a supported nonmono group can attain high
bit one (raw B or C). Hence if Q had at least two marks these
periods would imply a forbidden pure pair period of F'.
**Every equal-size fork of a robust noflow therefore has a mono
off-arm.**

For a mono off-arm on mark i, the unique normalized load is
A e_i, and equal width gives F'=L(F)+C e_i. Recenter both
profiles by A e_i. The first becomes G=F+A e_i, and the
second is exactly L(G), since L(A)=B and A+B+C=0. Both G and
L(G) are tau-invariant (tau fixes A e_i). Thus G is invariant
under tau and under L tau L. These transpositions generate L,
as tau (L tau L) tau = L. Consequently L(G)=G and **F'=F exactly**.
In particular the true support also agrees. At this equal-size
step, if every paired cap stayed the same, the exact state
would repeat immediately and we could pump out the fork.

## Charging and the complete size bound

On any path of nested rooted subtrees of a minimum-order noflow,
each fork either strictly increases the integer profile size or
strictly increases at least one capped coordinate. The total
number of forks is at most the available size increase plus the
sum of available cap increases. There is no per-plateau additive
allowance, because the equal mono leaves the entire profile fixed.

On an edge of the common Steiner core both complementary
profiles have full support. Each has at least ten loads:
the high span has dimension five, so at least five independent
nonzero high words occur and every such word has two distinct
tau mates. The profiles are disjoint in the 1,024-point normalized
ambient of a noflow. Thus each size lies in [10,1014].
In a rooted core corridor every marked cut has both sides
represented in all carried subtrees, so both cap entries are
at least one. There are at most 31·6 = 186 capped-coordinate
increments along such a corridor, and at most 1,004 size
increments. Hence at most 1,190 internal forks per reduced
edge. The earlier seedless branching kernel gives at most
62 reduced vertices and 61 reduced edges, hence at most
62 + 61·1,190 = 72,652 original core vertices.

Every attached exterior arm has proper support when the core
has an edge: cutting off an outside arm leaves full support
on its core side; if the arm were full, its edge would also
lie in the core. A proper-support arm has at most five marks.
Its normalized ambient has at most 256 points. In support size
at least two equality with its entire ambient would give a
pure pair period; size one is automatically smaller. Thus
the size along an exterior leaf-to-root path increases at most
255−1 = 254 times.

For the caps on that path, restrict masks to the final support
of the arm. Use the starting leaf's mark as reference outside
the selected side. There are at most 15 nontrivial cuts, each
starting at pair (0,1). Their sum caps can increase at most
7 each, hence at most 105 coordinate increments. This
restriction loses nothing: any original mask is either trivial
on the final support or is one of those masks up to complement,
which swaps coordinates. Trivial masks have constant pairs.
The same representative works throughout the path. Therefore
the rooted exterior height is at most 254+105 = 359 and each
such binary subtree has at most 2^360−1 vertices.

If I has an edge, its N core vertices each have original degree
three, so there are N+2 exterior arms (subtract 2(N−1) from 3N).
The whole tree has at most

    N + (N+2)(2^360−1) ≤ 72,654 · 2^360 − 2

vertices. If I has no edge, orient each tree edge toward its
unique full-support side when there is one. No edge can have
two full-support sides, and a partial orientation of a finite
tree has a sink. All incident arms at that sink have proper
support; their three-arm bound plus the sink is smaller. Since
72,654 < 2^17, the claimed strict power-of-two bound follows.

## Checks and an obstruction to colour-only replacement

Ordinary Lean proves translation/period identities, the exact
equal-mono identity, all clipped cut monotonicity and two-step
mono stabilization, and the numeric bounds. The cardinality
charge and full marked-tree kernel are the written proof above,
not a claimed end-to-end kernel elaboration. Independent
Python checks 1,023 exact paired cut entries by literal
internal assignments, 40 mixed-mono equalities forcing a pure
period, 79 equal-mono exact profile/support checks, and 79
nested replacement controls preserving all 31 pairs alongside
exact profiles and support. 42 of those initial profiles are
pure-period-free.

The exact K-free three-mark witness T in the separate literal
control has 15 profile points. Appending one mono fork keeps
the entire profile and support, but changes paired cap (2,3)
to (3,3) at mark cut {0}. Gluing an explicitly checked K-free
opposing arm, terminal cuts change from (3,4,4) to (4,4,4)
although flow compatibility is identical. A separate extension
of those same two arms to all six marks gives identical
K-free 120-point profiles and the same full support, with the
same sole bad old mark cut {0}. The larger fixed opposite in
that six-mark fixture need not be K-free. These are verified
deliberate counterexamples to colour-only pumping, not to
existence of a flow or to the six-mark conjecture.
