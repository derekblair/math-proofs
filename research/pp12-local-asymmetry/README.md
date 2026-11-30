# Complete three-fixed and one-fixed local classes

In the unsigned order-12 elation-semibiplane reduction, no derived
K12 one-factorization admits a fixed-point-free vertex involution
fixing exactly three matching colors. Its 661 invariant skeletons
were enumerated independently and cover every parity-feasible
support orbit. Both exact rooted searches reject every one of the
28,621 automorphism-eligible physical representatives. Separately,
a [direct parity proof](ONE-FIXED.md) excludes exactly one fixed
matching color without any rooted model hypothesis. A
[Lean 4.34.1 proof](lean/README.md) verifies the normalized
matching-partition statement; abstract relabeling remains a
separate written argument.

The [local asymmetry consequence](LOCAL-ASYMMETRY.md) assembles these
results with the previous four color counts and the local group and
fixed-vertex bounds. Every derived local K12 one-factorization is
asymmetric in this unsigned order-12 model. A type-preserving
automorphism group of such a quotient acts freely on points and blocks.
The existing order-four semiregular obstruction then implies its order
divides 18, and is at most two in the liftable case. These are not conclusions on the
existence of order-12 projective planes.

## Three fixed colors: exact census

Four moved matching-color pairs project onto four 2-factors on
six vertex blocks. The [cycle-incidence rank lemma](https://github.com/derekblair/math-proofs/blob/731f06e2f322cb263fcc60824db78b5e564f4e93/research/pp12-k6-five-fixed-support-skeletons/README.md)
applies unchanged to any number of moved pairs using at most two
occurrences per edge. Edge capacity and affine parity leave 93
viable orbits of 1,933 unordered support quadruple orbits (from
1,088,430 labeled multisets). Incidence via cycle components,
Gaussian elimination, and enumeration of the star-normalized
words agree exactly. The normalized alignment/phase words before
residual symmetries total 46,080 over 661 skeletons. The two
invariant-color skeleton generators match every set, and
Burnside's lemma checks the support and skeleton quotient counts.

Two independent gauges, one on root 0 acting by affine coordinates
and one on root 2 relabeling literal physical matchings, agree on
every orbit histogram, on all 28,621 eligible representatives,
and on 53,592 action checks. There are 32,437 marked orbits,
3,816 not free under the centralizer modulo the common flip.
Those would have an additional local automorphism, forbidden
by the prior group bound. One of the 93 feasible support orbits
has no free representative and is covered by that bound alone. An
[independent literal audit](independent/README.md) checks every roster
row and independently reconstructs the entire double-repeat support
family directly from labeled physical edges.

## Necessary rooted checks

As in the [five-fixed packet](https://github.com/derekblair/math-proofs/blob/731f06e2f322cb263fcc60824db78b5e564f4e93/research/pp12-k6-five-fixed-complete-exclusion/README.md),
each deleted vertex contributes a complete partition into five
rainbow 2-factors, and every root-overlap matrix has one 1 per
row and column with all other entries 2. These are necessary
unsigned constraints, not additional geometric hypotheses.
The [model note](MODEL.md) gives the overlap and duality arguments in full.
Two exact implementations use different domain generation,
cover branching, root orders and partner enumeration. Both
exclude all 28,621 rows. The common 69 fallback rows agree
on 488 compatible links, two paths, no triangles and no quartets.

Run `bash replay.sh` with Python 3, GNU/Linux coreutils and
a C++17 compiler. It regenerates both physical gauges and full
rooted transcripts, then checks their digests and exact audit.
The written reductions and computational exclusion are not an
end-to-end Lean proof of local asymmetry or plane existence.
