# Completing the rank-two local symmetry exclusion for order 12

This packet is the final type of the rank-two elementary abelian
case for derived K12 one-factorizations of unsigned order-12 elation
semibiplanes. Type 0 is the action of G≅C2² regular on three
four-vertex orbits. Earlier unsigned exclusions bound every local
automorphism group by four, so any candidate containing marked G
must have full local group equal to G and therefore no stabilizer
in N(G)/G. The complete unsigned test below excludes all its candidates.
Combined with the earlier rank-two classification and separate
type exclusions, every derived K12 factorization has vertex
automorphism group either trivial or C2. No statement here resolves arbitrary
involutory order-12 planes or plane existence.

## Source and independent complete census

Each regular vertex orbit is identified with the additive
two-bit group F2². The marked group translates all three
simultaneously. A normalizing map consists of a single common
GL(2,2) matrix acting on local coordinates, a permutation of the
three vertex orbits, and a choice of a target base point in each
orbit. All such choices indeed normalize and account for every
normalizing map. Divide by common translations, using the first
regular orbit's zero as the normalization. The resulting
|N(G)/G| is 6·6·4²=576 and the program independently checks its
576 permutations of eligible matching-orbit IDs are distinct.
The Lean model checks arithmetic, basic conjugation, and parameter
recoverability of the normalized vertex maps.

The generator enumerates all perfect matchings and retains their
G-orbits consisting of disjoint matchings. Exact covers by the
union supports of these orbits enumerate every invariant
one-factorization. Branching at each step on the orbit of any
uncovered edge is exhaustive. The primary search works on the
21 graph-edge orbits, canonizes under N(G)/G, and checks
stabilizer orders. It finds 7,191,936 labeled covers and 13,341
marked normalizer orbits; 11,679 are free.

The second implementation works in the 66 physical-edge
coordinates. It independently regenerates all matching orbits and
normalizer maps using their literal label action. It counts all
labeled covers by a memoized exact-cover recurrence. To identify
nonfree covers it lists, for each nonidentity normalizer map,
all unions of eligible orbits closed under that map. Such a
subset must be a union of eligible cycles of matching-orbit IDs,
where a cycle is eligible iff its parts have disjoint supports.
Exact cover on those cycle supports enumerates every fixed cover.
The aggregate fixed incidences total 492,480, deduplicating
to 464,832 distinct nonfree covers using injective 9-bit packing
for each of at most eleven sorted IDs into 128 bits. No hash
collision can identify distinct covers (the keys, not just their
hashes, are compared). Exactly 6,727,104 labeled covers are free.
The independent program verifies that the supplied 11,679
representatives are valid covers inducing disjoint orbits
of size 576; the summed size equals that independently counted
total. This proves representative coverage without trusting the
primary canonical filter.

## Necessary unsigned overlap and direct checks

The elation semibiplane block model has twelve row and column
classes of size six with permutation blocks; see
[Moorhouse, Planes, Semibiplanes and Related Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf).
At a root row, its twelve incident columns, one per class, are the
vertices of K12. Each outside row meets two such columns, and
each pair meets exactly one such row. Each outside row class is
a perfect matching (one edge at every vertex), giving one edge
colour. A nonroot column in class j meets one row of the root
class (its anchor), plus a 2-factor of K12−j: each other root
column meets it in two outside rows, and the permutation
blocks give one edge per colour. Across all five nonroot
columns in class j the 2-factors partition K12−j. Two nonroot
columns in different classes have two common rows; one is
a common anchor iff they have matching anchors. Therefore
in any pair of such partitions, each row and column of the
5×5 intersection table permutes (1,2,2,2,2).

This census test enumerates every rainbow 2-factor by picking
one edge per colour and capping degrees by two. At completion
eleven edges on eleven vertices force every degree to be two.
Recursing on the unique factor through an uncovered edge
exhausts the complete partitions. The domains at 0,4,8 represent
all three vertex-orbit domain sizes, since translating a
vertex bijects the entire domains. Use the first two vertices
of the smallest-domain orbit for the first pair test (ties in
coordinate order), minimizing the possible product of domain
sizes. The third vertex is the next in that same orbit; if
a triangle survives, the fourth vertex is tested against
all three chosen partitions. Every partition choice in each
of these classes is still independent. No choice is
assumed to carry the factorization's symmetries.

The primary scan obtains the remaining domains of the chosen
orbit by translations of the entire first domain. The separate
implementation directly regenerates each used physical
domain using different edge indexing and different rainbow
and cover branch orders. The two programs are audited
row-by-row on four disjoint contiguous index intervals of the
immutable roster, ending at 11,679. All range endpoints and
SHA256 roster data are pinned.

The exact audited results are:

| Roster interval | Candidates | Minimized first pairs | Links | Two-step paths | Closures |
|---|---:|---:|---:|---:|---:|
| 0–2919 | 2920 | 375488336 | 2310 | 5 | 0 |
| 2920–5839 | 2920 | 169828869 | 640 | 0 | 0 |
| 5840–8759 | 2920 | 188868468 | 584 | 4 | 0 |
| 8760–11678 | 2919 | 193385379 | 525 | 3 | 0 |
| Total | 11679 | 927571052 | 4059 | 12 | 0 |

Every range's primary and independent tables matched exactly.
Across the complete roster, there are 327 factorizations with
empty minimum domains. The fixed (0,1) pair would have
1,718,284,747 comparisons. None of the twelve paths closes
even the triangle, so the additional fourth-vertex check is
unused. The exact partition count cap is 20,000 per domain;
the largest observed domain has 8,941 partitions. No case
was skipped or killed by a resource limit.

Run `sh replay.sh` with Python 3, a C++17 compiler and Lean 4.
Set TMPDIR to an isolated workspace directory. Replay uses
at most two simultaneous workers; their exact indexes and
complete agreement are checked against the frozen tables.
The reach of Lean here is finite coordinate normalizer
arithmetic, not the incidence argument or scan programs.

## Global consequence for liftable quotients

Let Γ=Aut⁺(Q) be the group of type-preserving automorphisms of a
liftable order-12 elation quotient. Prior signing results imply
it is a 2-group. A row stabilizer acts faithfully on its derived
K12 one-factorization: fixing the twelve incident root columns
fixes all outside rows (each is determined by its pair of
root columns), then fixes each nonroot column (its outside
2-factor is a nonempty distinct set within its fixed class).
Each anchor is the unique row of the preserved root class
incident to any one of its now-fixed columns, so is fixed too.
This proves faithfulness on the full incidence structure.
Since the order-four local actions are excluded, each row
stabilizer has order at most two. For |Γ|≥2, every
Γ-orbit on the 72 rows then has size divisible by |Γ|/2.
Hence |Γ|≤16 by v₂(72)=3. This only bounds type-preserving
automorphisms of a liftable quotient, not dualities or
arbitrary unsigned quotients.

The archived primary row logs are sharded by line into ordered text files; replay concatenates them byte-for-byte.
