# A three-layer synchronous strand obstruction

Let the three disjoint layers of the auxiliary graph M each have
s sites. Between each pair of consecutive layers assume that every
site on each side has exactly two neighbors on the other side.
This is a synchronous clean strip of frontier width 2s. If s<=14,
then M contains a C4 or C8 within these three layers. Hence in the
Ducoffe–Dumitru high/cubic model the full graph has a C8 or C16 by
the ordinary doubling lift. The theorem does not apply to an
arbitrary asynchronous run of the same frontier width.

For each site in an outer layer put an edge between its two neighbors
in the middle layer. A repeated projected edge, even if the two
witnesses are on opposite outer layers, gives a genuine M C4.
Therefore the combined projected graph is simple and 4-regular:
each middle site has two neighbors on each side, contributing four
distinct incident projected edges. A simple C4 in the projection
gives a genuine M C8. Indeed each projected edge has its unique,
unshared outer owner, because an owner has precisely two neighbors
in the middle layer. The four owners are thus distinct, with no
need to alternate colors or outer sides.

Suppose neither cycle occurs. In the projected graph any two
different vertices have at most one common neighbor, so the
middle-site wedges inject into the unordered pairs of middle
sites. This gives s*C(4,2)<=C(s,2), hence s>=13. If s=13 the count
is exact, so every edge has one common neighbor at its two ends,
i.e. lies in exactly one triangle. But there are 26 edges, not
divisible by 3.

If s=14, each site has exactly 12 other sites sharing a common
neighbor (the twelve 2-step paths through four neighbors avoiding
backtracking have distinct endpoints). Precisely one other site
is missing and missingness is symmetric. Thus the missing-pair
permutation P is a perfect matching without fixed points. If A is
the adjacency matrix, and J the all-ones matrix, then A^2=3I+J-P.
A commutes with J (it is 4-regular), hence commutes with P and
leaves P's two eigenspaces invariant. Each eigenspace has
dimension 7. On the +1 space, constants furnish A-eigenvalue 4;
on its six-dimensional orthogonal complement A^2=2I, so the
contribution to trace there is an integer multiple of sqrt(2).
On the -1 space A^2=4I, so the trace there is 2 times an odd
integer. Since A has zero diagonal, the total trace is zero.
Irrationality of sqrt(2) forces its coefficient to vanish, but
4 plus 2 times an odd integer cannot vanish. Contradiction.

This is a written proof; not a claim of Lean verification or
unrestricted density improvement. The use of standard wedge
counting and spectrum is not a priority claim.

The local three-layer bound is sharp at s=15. Use the explicit red
and blue 2-factors in SyncSharp.lean on 15 middle vertices. For each red
edge create a preceding-layer site adjacent to its two endpoints; do
the same with blue on the following layer. Thus the literal three-layer
graph is the one-subdivision of the simple union. Ordinary Lean proves
that both factors are 2-regular and their union has no C4 by pairwise
common-neighbor counts. Hence the subdivision has neither C4 nor C8.
This only exhibits three consecutive layers, not an indefinitely
extendable synchronous strip. The upper bound concerns three layers
of strict consecutive-layer incidence, not arbitrary asynchronous
frontiers with width 28.
