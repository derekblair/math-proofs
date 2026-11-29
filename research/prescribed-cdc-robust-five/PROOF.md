# Five marked circuits with a spanning-tree complement

**Claim.** Let G be a cyclically 4-edge-connected cubic graph and S a
prescribed even edge set consisting of exactly five disjoint circuits.
Assume T=G−E(S) is a spanning tree. Then G/E(S) admits a nowhere-zero
4-flow. Thus G has a 5-cycle double cover containing S as one even
member, by Theorem 3.1 of
[Hoffmann–Ostenhof, Zhang and Zhang (2019)](https://doi.org/10.1016/j.ejc.2019.06.006).

This is the five-circuit case of their Problem 5.1, not the unlimited
case and not the general 5-cycle double cover conjecture. The proof
below combines a finite exhaustive calculation with a small
mathematical contradiction. The compressed census is checked by
C++ replays; the terminal-cut and flux semantics, re-rooting, cardinal
bound and numerical contradiction have Lean proofs. The entire
calculation and graph reduction have **not** been formalized in Lean.
ClosureBridge.lean additionally proves an all-size robust marked-tree theorem
conditional on the stated finite checked table and local rich propagation;
it does not silently import them as Lean facts.

## Reduction and finite algebra

The leaves of T are exactly the vertices of S and carry their circuit
labels, called marks; all other vertices have tree degree three. The
quotient identifies leaves with the same mark. Every cut separating
some nonempty proper group of marks has size at least four: in G both
shores contain an entire prescribed circuit, and no S-edge crosses.
Call this condition robust.

An oriented half of an edge cut is a rooted full binary tree with a
virtual stem. Fix its nonzero stem color A in F₂², and choose B≠0,A;
the third nonzero color is C=A+B. A profile is the attainable mark
flux: balance colors at each nonleaf and sum their incident colors
at each repeated mark. Its total sum is the stem color. In particular
it is nonempty. Write a boundary point as (p,v) with five even mark
bits in each coordinate (four are free); its actual flux is
A·(v+t)+B·p for the chosen odd reference mark vector t=e_4.
The fifth coordinates are recovered by parity. Fixing the stem
color loses no zero-flow solution: the full palette automorphism
group is transitive on the nonzero colors.

Swapping B,C while keeping A induces tau(p,v)=(p,v+p). A profile
is tau-invariant. If the two child profiles are X,Y with respective
points (p,v),(q,w), their possible flux after one orientation of
the B,C child stems is (v+q+w,p+w), using the above reference after
the addition. The fork profile is the complete union of that set
and its tau image. Thus:
- Fork is symmetric and equivariant under common mark permutation.
  Each single oriented sum is injective in one child point when the
  other point is fixed, so profile size never decreases above a child.
- Fork profile size is at most 2|X||Y|. A strict sum of child sizes
  above 256 gives a full oriented profile by the pigeonhole bound.
- Two sides of a normalized stem support a flow exactly when their
  profiles meet. If either is full they meet.

Rich means containing a vertical fiber or horizontal row in the
16×16 coordinate grid; profiles not rich are thin. A horizontal row
also supplies a full tau-diagonal. Joining a fiber with one point
produces a whole row. Joining a row with a point produces a fiber,
while its tau-diagonal produces a row by the opposite orientation.
This works whichever child is rich. So richness is inherited, and
an inherited rich profile has a row. A row meets any opposite rich
profile: directly a fiber, or the opposite row's full tau-diagonal.
Consequently in a no-flow tree, choose any rich directed half and
descend into rich children until finding a rich birth (a rich
parent of two thin children). Across its stem, any opposite rich
half cannot be inherited since that would have a row, and must be a
rich birth too. If there are no rich directed halves, every split
is thin against thin. It is enough to enumerate thin profiles and
rich births, and all potential no-flow trees have such a split.
See [the prior symbolic writeup](../prescribed-cdc-five-symbolic/README.md)
for local algebra details.

For a pair i,j of marks let K_ij be the four-element subgroup which
can add any palette value on i and j together. If a profile is
invariant under K_ij, every ancestor has this invariance: both
palette relabeling and tau preserve the subgroup and Minkowski sum
preserves invariance of either summand. In the whole tree merge the
two marks. Terminal robustness is preserved, so the four-mark
theorem in this draft supplies a flow of the merged quotient.
Its old flux may be nonzero only at i and j, with equal defects.
The chosen half's K_ij invariance cancels the defects without
affecting its stem color, giving a flow on the five-mark quotient.
It follows that in a hypothetical no-flow tree no directed half
or descendant has such a subgroup. We discard K_ij profiles
throughout. This proof needs the robust four-mark flow-existence
result, not its stronger relative-demand statement.

## A safe simultaneous cut filter

For a fixed mark bipartition, let (a,b) be the two minimum cut
costs of a rooted half when its virtual parent has prescribed
side 0 or 1, counting its stem edge. Equal-mark leaves are forced
to their prescribed side. For children (a,b),(c,d), the parent
pair is

    (min(a+c,1+b+d), min(1+a+c,b+d)).

Values can be clipped at four before or after this recurrence;
the operation is monotone in each coordinate. Complementing the
mark assignment exchanges the coordinates. Changing just the
virtual parent side changes a minimum by at most one. Hence both
coordinates lie in {0,...,4} with |a−b|≤1. If two such points
are incomparable under componentwise comparison, they must be
(r,r+1),(r+1,r) for a single r. Consequently a Pareto maximum
set is empty, a singleton (13 possibilities), or one of four
crossed pairs, exactly 18 table types.

Gluing two halves across a real stem gives a cut of size at least
four for this mark bipartition exactly when both coordinate sums
are ≥4. One way to see this is to subdivide that stem by a
virtual vertex: minimizing over its two sides counts the original
crossing cost, since an optimal virtual vertex can share an
endpoint's side. Lean files CutSemantics and FluxSemantics prove
these min/glue facts and the normalized profile's underlying
relational semantics for arbitrary-depth rooted trees.

For each profile and each complementary mark bipartition, keep
the Pareto maxima of all coordinate pairs realized by *any*
underlying half with that profile. The checker can overapproximate
by treating different bipartitions independently. It never assumes
all maxima come from the same tree. A hypothetical robust pair
must nevertheless pass every complementary-cut test: its true
pair of branch designs supplies, for each bipartition, two
dominating table points whose sums are ≥4 in both coordinates.
Use 15 representatives for the 30 nontrivial splits. The empty
split is stored as a harmless 16th coordinate.

## Exhaustion and local obstruction

Both solvers use all 120 permutations of the five marks, retaining
one representative for each orbit. Distinct labeled instances
of the second profile are paired with a fixed first representative;
a common permutation transports any ordered pair to that form.
Fork symmetry permits one absolute order on the representative pair.
For cut states, saturate by every permutation fixing the canonical
color profile. This ensures that the selected transporter of any
labeled profile does not miss cut values for a different transporter.
Complementary split representatives use the same permutation, with
the coordinate order reversed when the chosen representative changes.

The generator fast.cpp computes the finite thin closure from a
singleton seed, all labels obtained by orbit. For each newly
discovered representative it computes the fork with all previously
seen representatives and their distinct relative labelings. It
omits full, rich and K_ij outcomes. No imposed bound is reached.
It outputs 3,796 canonical thin profiles after 627,490,800 relative
joins. The independent ordering in paircheck.cpp consumes this
table, rechecks every thin pair (628,544,295 relative joins),
rejects a missing retained thin product, and constructs 48,011
nonfull non-K rich births. The relative join counts can differ
because absolute representative ordering changes which distinct
label orbit is iterated. The finite checks are not a search at
some maximum size of underlying tree.

In paircheck.cpp thin profiles are traversed by profile cardinality.
Forks never decrease it, so earlier size layers cannot be changed
by products with a currently larger child. Propagate cut maxima
from the singleton seed up through every product, repeating each
same-size layer until it is stable. A transition to any rich birth
contributes cut maxima to its profile but births do not need to
be used as inputs. The finite upper-closed/dominance invariant is
inductive: at every legal thin node or rich birth the calculated
maxima dominate each actual cut pair, independent of underlying
depth, because the fork recurrence is monotone.

Of 406,799,787 disjoint relative split pairs in the retained classes,
only nine can satisfy even the relaxed complementary-cut test. The
extra optional projection screen leaves the same nine and may be
ignored in this argument. Every one has one rich side and one thin
side. The sorted-by-output-order pairs of cardinalities are

    (254,2), (252,4), (252,2), (254,1), (255,1),
    (254,1), (254,1), (248,4), (248,8).

In particular no thin/thin or rich/rich split can occur in a
hypothetical robust no-flow tree. There must therefore be a rich
birth facing a thin side, so at the birth's trivalent vertex all
three arms A,B,C are thin. Re-root at each of the three adjacent
edges. Each split is still the **same** robust no-flow quotient
and compares one thin arm with the fork of the other two thin
arms. That fork is neither full nor a K_ij profile, so it is
retained as thin or a rich birth. Each split must therefore appear
among the nine relative types up to relabeling/exchange. Since
every arm is thin, each arm has at most eight attainable points.
But the fork of any two such arms has at most 2·8·8=128 points,
strictly below 248, the smallest large-side profile from the
census. This is a contradiction. It does not matter whether any
of the nine cut relaxations individually came from a single
literal tree: their joint re-root pattern is impossible.

## Replays, prior scope and limitations

From the repository root run `lake env bash research/prescribed-cdc-robust-five/replay.sh` (standard C++20 compiler, Python 3, Lean 4.27
with the repository's pinned mathlib). It rebuilds the profiles
and cut data from scratch, checks expected counts and exact
hashes, reconstructs the nine-row summary and replays all Lean
files. The generator and main census are substantial native
runs. The separate direct C++ fixture uses all three literal
colors and uncompressed bitwise fluxes on 700 rooted three-arm
controls, checks relabeling, K_ij invariance, and checks cut
values against literal side assignments and glued costs. It is
a cross-check, not the proof of the computed closure. An
[alternate componentwise-cut checker](ALT.md), using a looser
cut upper bound and different traversal, also returns exactly
nine admissible giant/tiny cases and zero outside the envelope.
It shares the normalized flux table with the main checker; in
turn opcheck.cpp validates that common flux algebra directly.
Set `CHECK_ALTERNATE=1` to replay both cut checkers.

The 2019 paper's printed tree-complement result is for at most
three circuits. [Li et al. (2025)](https://doi.org/10.1016/j.disc.2025.114515)
use floor(ε+5w/2)≤8, whereas ε=0 and w=5 give 12.
[Oum's 2026 exposition](https://arxiv.org/abs/2607.16356) concerns
an unconstrained 8-cycle double cover and does not give a
prescribed member or quotient 4-flow. [Goel's Theorem 20.1](https://hexagonmath.org/pdf/2611.00520v3)
limits exceptional degree-three singleton star cuts, not the
number of contracted circuit vertices. The proposed quotients
have at least 18 distinct uncontracted cubic stars: the five
prescribed circuits each have length at least four by robustness,
and for cubic G, |E(S)|=|V(G)|/2+1. No prior primary theorem
matching the five-circuit statement was located; this is not an
exhaustive claim of historical priority. The result does not cover
six circuits, arbitrary bridgeless rather than cyclically
4-edge-connected hosts, or non-tree complements. No full graph or
finite C++ census kernel certification in Lean is claimed.
