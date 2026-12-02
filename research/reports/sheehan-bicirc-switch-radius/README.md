# Sharp switch radii in a 4-regular Hamiltonian family

For every integer m ≥ 4, put left and right vertices L_i and R_i over
the residues modulo m. Join L_i to R_(i+d) for d ∈ {−1,0,1,2}. Let C
use the shifts −1 and 0. Each shift is a perfect matching; two shifts
differing by one give a Hamiltonian cycle. Thus C and its complement
are both Hamiltonian. All four shifts are distinct, so this is a
simple 4-regular graph.

For a different spanning 2-factor F, let k = |E(F) ∖ E(C)|, which also
equals the number of removed edges. Then:

- The minimum k over all different 2-factors is **ceil(m/3)**.
- The minimum k over all different Hamiltonian cycles is **floor(m/2)**.

In particular, on 2m vertices the given Hamiltonian cycle is isolated
under exchanges replacing fewer than floor(m/2) edges. No fixed
exchange radius finds a second Hamiltonian cycle in every simple
4-regular graph, even in this 4-vertex-connected family. This does
not rule out algorithms with intermediate non-Hamiltonian states,
or a bound only on the number of reversed segments while the number
of cuts is unbounded. It is not a counterexample to Sheehan.

## Signed winding

Color deleted C edges red, and orient them R→L. Color added edges
blue, oriented L→R. The degrees of F and C coincide at every
vertex, so the directed difference is balanced and partitions into
directed simple circuits. A circuit alternates blue and red. Its
consecutive L-indices advance by b−r in {1,2,3}, where b ∈ {1,2}
is a blue offset, and r ∈ {−1,0} the next deleted red offset.
Each circuit has strictly positive integer winding around the
residues. If the total winding is w, then m·w ≤ 3k. This gives
the 2-factor lower bound. If w≥2, it gives k≥2m/3, larger than
the required Hamiltonian bound.

## One-winding component count

If w=1, there is only one circuit in the difference. Its left
indices occur in the same cyclic order as on C, with distinct
indices because every advance is positive and the total is m.
Index the k removed red edges by those left vertices. Along C the
traversal is L_i, R_i, L_(i+1). Cut j comes immediately before its
L-vertex if its offset r_j is −1, and immediately after if r_j=0;
the cut order therefore agrees with the circuit order. Contract
the retained C-path between cut j and cut j+1 to a vertex g_j.
The blue chord from the L-end of cut j to the R-end of cut j+1
now has these endpoints (indices modulo k):

| r_j | r_(j+1) | Chord endpoints |
| --- | --- | --- |
| −1 | −1 | g_j, g_j |
| −1 | 0 | g_j, g_(j+1) |
| 0 | −1 | g_(j−1), g_j |
| 0 | 0 | g_(j−1), g_(j+1) |

If all cuts are zero, the contracted graph has gcd(k,2) components
because each chord joins cyclic indices at distance two. Otherwise
each negative cut is a boundary between the preceding and following
blocks of gaps: no chord crosses that boundary, as the table shows.
Between two successive negative cuts, a block of length at least two
has a chord linking its first two gaps and chords linking every
pair of gaps at linear distance two. Thus the even and odd chains
in that block are connected to each other. A singleton block is
already connected. The number of connected components is exactly
the number of negative cuts. Contracting paths preserves this count.

So if F is Hamiltonian and w=1, it deletes at most one negative cut,
and m = sum(b) + number of negative cuts ≤ 2k+1. This proves
k≥floor(m/2). Together with the higher-winding case this lower bound
holds without any assumption about the shape of F.

## Infinite equality constructions

Take any cyclic sequence of deleted shifts r_0,…,r_(k−1) and blue
shifts b_0,…,b_(k−1) whose advances b_j−r_(j+1) sum to m. Starting
at L_0, add the chord to R_(i+b_j), delete the red edge from
that R-vertex to L_(i+b_j−r_(j+1)), and continue. Each advance is
between one and three. All L endpoints are distinct. The R endpoints
are also distinct: each is in the integer interval just after its
current left index and at or before the next one, with the intervals
pairwise disjoint before reducing modulo m. Thus the operation
really is an alternating circuit and preserves degree two.

For k=ceil(m/3), take every r_j=−1 and choose b_j=1 or 2 so the
advances are twos and threes summing to m (2k≤m≤3k for m≥4).
The resulting 2-factor has exactly k components. For k=floor(m/2),
delete exactly one negative cut. Use all b_j=2 for odd m, or
exactly one b_j=1 and all remaining b_j=2 for even m. This time
the sum is m and the one-negative-cut criterion gives a Hamiltonian
cycle. Both equalities are attained at every m≥4.

## Connectivity of the host

Relabel L_i as 2i and R_i as 2i−1. The host is the circulant on
2m vertices with undirected steps one and three. After deleting at
most three vertices, the surviving ±1 edges form runs on this
cycle. A two-deletion gap between runs is bridged by a step-three
edge. A one-deletion gap is bridged if one of its adjacent runs has
length at least two. An unbridged singleton gap therefore entails
three specific deletions: the gap itself and the vertices just
outside its two singleton adjacent runs. In that case, the two
other gaps each meet the remaining long run and are bridged, so the
two singleton runs are joined through it. A gap of three deletions
leaves only one run. Thus every deletion of fewer than four vertices
leaves the graph connected, and its vertex connectivity is four
because it is 4-regular.

## Verification and related work

From the repository's configured Lean project directory, run
`bash /path/to/sheehan-bicirc-switch-radius/verify.sh`. Lean checks the
exact numerical lower bounds and equality compositions, the parity
connectivity implication, and path confinement in one block. The
graph-to-winding and contraction reductions above are written
proofs, not a claim of end-to-end Lean formalization. Python also
enumerates every 2-factor and tests full connectivity, independent
of the construction, for m=4 through 13, and verifies both explicit
families through m=1024.

A fixed number of edge substitutions is the standard reconfiguration
notion (see [Takaoka, 2018](https://www.mdpi.com/1999-4893/11/9/140)).
The bicirculant notation and two-offset Hamiltonicity are recorded in
[On the Existence of a Second Hamilton Cycle in Hamiltonian Graphs](https://central.bac-lac.gc.ca/.item?app=Library&id=TC-OOU-30290&oclc_number=1032902633&op=pdf).
High-girth starting cycles also give a qualitative obstruction to
constant-radius moves (compare [Linial and Simkin](https://arxiv.org/abs/1911.09640));
the argument here gives exact linear radii in a family with many
short uncolored cycles. The literature check was limited to accessible
public sources; it is not a priority claim. The degree-17 result of
[Liu, Liu and Ning](https://arxiv.org/abs/2611.06985) does not settle
degree four.
