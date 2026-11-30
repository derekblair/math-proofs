# Exact physical normal form for five fixed colors on K12

A fixed-point-free local involution of a K12 one-factorization fixing
exactly five matching colors has three conjugate pairs of moved colors.
Each transposition pair of vertices is one collapsed block. The three
moved-color supports are simple spanning 2-factors, with multiplicity
at most two on each collapsed edge. The separate structural support
and invariant-color census files are included. This packet provides
the complete physical representative generator and independently checked roster.
There is no rooted exclusion, no geometric extension of a local
involution, no full five-fixed result, and no plane-existence claim.

## Alignment and phase coordinates

Write each vertex as (block, endpoint bit). A support edge consists
of two physical edges of one of two alignments, both used by the two
conjugate colors together. An edge in two supports uses complementary
alignments. After choosing ordered slots for the three support
occurrences, record one alignment bit per collapsed edge: the
alignment of the first moved slot using it, or of the first fixed
color using it if neither support uses it. The remaining occurrence
uses the complementary alignment. The first occurrence convention
requires all residual capacities filled; this is checked exactly.

For each oriented cycle in a moved support, put t(v) equal to the
endpoint bit of one color at the outgoing edge. Its other incident
edge uses the opposite endpoint. The edge alignment on u→v is
t(u)+t(v)+1 over F2. Therefore alignment XOR around the cycle equals
its length modulo two, and these equations suffice to reconstruct
the matching from one start bit per cycle component. Interchanging
the two colors negates all its starts simultaneously. A six-cycle
has no remaining phase. A two-triangle support has one explicit
relative bit, the XOR of its two starts.

Changing the vertex-pair gauge adds the associated cut to the 15
alignment bits and toggles any phase whose two starts contain the
flipped block. Each vertex cut affects exactly its star coordinate
for a star centered at the chosen gauge root. Fixing these five
coordinates gives a unique gauge representative modulo simultaneous
flip; the latter is a genuine vertex automorphism of every marked
factorization. We enumerate all normalized alignment words satisfying
the exact parity equations and all independent relative bits.

## Label conventions and exact physical action

Two moved support occurrences can coincide only for a six-cycle:
a common triangle would force both odd parity assignments to be
complementary, which reverses one triangle parity. No support can
occur three times by edge capacity. For two equal six-cycle supports,
interchanging their names complements the entire support mask,
without adding a phase. A fixed matching pattern may also occur
twice. Its label swap toggles its fixed edge mask, outside the moved
union. Such repeated-pattern masks are disjoint and nonempty
(two patterns with the same loops would use the same transposition).
Thus these toggles are independent before gauge normalization.
Take the minimum normalized word among every optional exact toggle.
A nontrivial kernel after the gauge step means a nonconstant vertex
gauge realizes a color-label exchange, producing an automorphism
outside the common flip. The code counts this kernel, rather than
assuming label swaps always stay independent after gauging.

For a support triple and fixed skeleton, a block permutation
preserving them transports the first-occurrence conventions.
If it interchanges the order of occupants of a common edge,
complement that edge's bit. On edges without a moved slot,
track the fixed-color occurrence order instead. When supports repeat,
pick either slot permutation; the two differ by the optional repeated
support toggle. For a triangle-relative bit, transport the two source
endpoint bits to the target roots, complementing a bit if the
orientation reverses at that root. Their XOR is the transported
phase. Taking the minimum gauge/toggle word makes this action
well-defined.

The primary computes this induced action abstractly in the star
rooted at block 0. The alternate expands actual physical edges and
relabels every endpoint, re-extracts all conjugate matching pairs
and their relative phases, and normalizes with the star rooted at
block 2. For each representative and stabilizer element it checks
that the physical image also agrees with the abstract rule in the
second gauge. The alternate then identifies exactly one supplied
physical row for every free orbit. All raw rows are directly checked
as K12 factorizations, with five fixed colors and with the claimed
support triple. A nontrivial block stabilizer, or a nontrivial pure
gauge/label kernel, lifts to a vertex automorphism other than the
common flip. Such cases cannot occur under the earlier local
bound |Aut|≤2. This leaves exactly the free orbit roster.

## Complete replay

The exact structural census has 60 viable triple-support orbits and
1,723 normalized fixed-color skeletons. There are 224,128 alignment
and phase words before the fixed-pattern/support stabilizer quotient.
The two gauge censuses compare exactly on every stabilizer
histogram and on every listed free physical representative. There
are 156,954 free representatives: 3,799 for loop profile (6),
49,816 for (4,2), and 103,339 for (2,2,2). The alternate checks
233,942 abstract-versus-physical actions in the independent root-2
gauge. The exact gauge-kernel checker independently certifies that
none of the 1,723 skeletons actually has a nontrivial pure kernel.

The all-state stress check additionally uses support IDs 13, 14,
and 150. These include a repeated six-cycle with zero relative
phases, a repeated six-cycle with one phase, and three distinct
double-triangle supports with three phases. It tests every normalized
state and every relevant relabeling in both gauges.

Replay with `sh replay.sh` (Python 3). The multi-megabyte physical
roster is generated from exact source, not distributed as data.
Its deterministic SHA-256 is checked before the alternate consumes
it. The alternate streams input rows in the declared support/skeleton
order; it consumes all submitted rows, with no unprocessed suffix.
The independent direct checker verifies each physical row and exact
uniqueness without relying on hashes of its representation.
This packet does not test any rooted overlap domains or exclude any
one-factorization on geometric grounds.
