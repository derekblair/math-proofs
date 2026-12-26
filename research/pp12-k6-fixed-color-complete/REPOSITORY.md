# Completing the local color-fixing fixed-point-free involution exclusion

This packet rules out fixed-point-free vertex involutions that fix all
eleven matching colors in a derived K12 one-factorization of an order-12
elation semibiplane, with transposition-edge profiles (4,2) and (2,2,2).
The separate exhaustive (6) case is pinned by SHA256
`9ab48f16c679d32ce176adafffa967861627d606a9c7391d82d3dccfa0e760f9`
(PP12-K6-Color-Fixing-Full-Loop-Exclusion.tar.gz). Together all
color-fixing fixed-point-free involutions are forbidden locally.
The cases fixing fewer than eleven colors were not searched here;
there is no general fixed-point-free symmetry or order-12 plane
existence exclusion.

## Complete coordinate skeletons

An invariant color is a perfect matching of the twelve vertices
which commutes with the common flip on six vertex pairs. On each
pair block it either takes the transposition edge (a loop), or
matches its two vertices to the vertices of another pair by one
of two equivariant alignments. Each transposition edge is fixed
as an unordered pair, so its color is fixed. The positive sizes
of loop sets across the invariant colors are even and partition
six, hence they have profile (6), (4,2), or (2,2,2).

All eleven colors are invariant in this packet. Their collapsed
colors are involutive matchings on six pair-block vertices with
a loop at every unmatched block. The allowed 76 colors are the
15 no-loop perfect matchings, 45 matchings with two loops,
15 colors with four loops, and the all-loop color. Across the
eleven color occurrences exactly one loop must be used at each
block. For each cross edge the two available alignments both
occur, once each. Thus a skeleton consists of collapsed
colors whose loop supports partition six and whose cross
edge multiplicities are all exactly two.

For (4,2), choose the four-loop vertex set and a matching on the
four vertices not looped by the other special color. The two
remaining vertices in the four-loop color are paired uniquely.
This gives 45 ordered-by-size loop choices. For (2,2,2), choose
a matching partition of the six vertices into three loop pairs
and, for each pair, one of three matchings on the four other
vertices. This gives 405 loop choices. These generate every
loop-bearing color set exactly once. Complete each by no-loop
perfect matchings on the residual cross capacities. One recursion
completes a chosen residual edge's multiplicity in a single
branch; an independent recursion instead sets each possible
matching's multiplicity in turn. Both reproduce these exact
totals and normalization by all 720 block permutations:

| Positive loop sizes | Labeled coordinate skeletons | S6 skeleton orbits | Free representatives |
|---|---:|---:|---:|
| (4,2) | 675 | 4 | 507 |
| (2,2,2) | 3705 | 22 | 3182 |

## Physical lifts and independent free-coverage checks

At each of the fifteen cross edges choose an alignment bit for
its first occurrence; its other occurrence receives the opposite
alignment. These bits determine literal perfect matchings, and
every literal lift determines such bits. The loop edges are fixed
and contribute no extra bit. Pair-block gauge flips change
cross-edge bits by vertex cuts; the common flip is the marked
involution, so gauge has five degrees of freedom. Repeated
collapsed colors can be exchanged without changing the
one-factorization, adding the support mask of the corresponding
perfect matching. Such repeats can only be no-loop colors;
and their supports are pairwise disjoint since a duplicate
exhausts both copies of each of its edges.

For all 26 concrete skeletons, the span of duplicate supports
meets the cut space trivially; both the independent physical
circuit and the finite Lean mask checks verify this. Thus there
is no pure-gauge stabilizer besides the marked common flip.
The primary circuit reduces the literal space F2^15 modulo
cuts and duplicate supports. A skeleton symmetry permutes
the edge bits and adds a translation when the first occurrence
of an edge becomes the second. Different choices for identical
copies differ by duplicate swaps, so this defines an action
on the quotient. The independent version constructs physical
matchings directly in tree gauge (all bits on a star zero),
canonizes over duplicate-color exchanges, physically permutes
vertices under the skeleton stabilizer, and gauges again.
Both give identical per-skeleton profile and stabilizer counts,
and the independent replay validates that exactly one
representative per free orbit appears in the 3,689-case roster.

If the marked normalizer quotient has a nonidentity stabilizer
at a profile, its block map can be combined with a gauge flip
to preserve the actual unlabelled factorization; duplicate
color exchanges have no physical effect. It then has a vertex
automorphism outside the marked involution group, excluded by
the previous local bound |Aut|≤2. No assumption about the
involution acting on chosen rooted partitions is needed.

## Exact rooted test

The unsigned block model from
[Moorhouse, Planes, Semibiplanes and Related Complexes, §2](https://ericmoorhouse.org/pub/planes.pdf)
has twelve row and column classes with six members each and
permutation blocks. At the root row its twelve incident
columns are vertices, each outside row is uniquely its
incident pair, and the outside row classes are matching
colors. Each nonroot column in class j meets each other
root column twice, uses one edge-row of every color, and
uses one row in the root row's class (its anchor). The
nonroot columns at j therefore give a partition of K12−j
into five rainbow 2-factors. Columns of distinct classes
share two rows, one of which is a common anchor iff the
anchor labels agree. Consequently the table of overlap
sizes of the two deleted partitions must have every row
and column permuting (1,2,2,2,2). Ignoring consistency of
anchor bijections across multiple roots only relaxes the test.

Exact rainbow enumeration chooses one edge per color with
degree at most 2; eleven edges on eleven vertices force
degree 2 everywhere. Branching on an uncovered edge's unique
covering factor gives the complete partition domain.
The primary adaptive solver visits moving pair representatives
4,6,8,10 in that order and translates the partner domains
by the common flip. The alternative visits them in reverse
and directly regenerates the partner domains in separate
edge coordinates with a different branch order. The
unvisited pair representatives are not needed for these
certificates. Each solver rejects immediately on an empty
visited domain, or on an exhaustive zero join to its partner.
A positive probe or a probe skipped for size only continues.
If these do not reject, it exhausts the three- and four-vertex
relaxations from the two lowest cardinality visited domains.
No correlated partition choice under the involution is assumed.

Both exact complete scan rows cover every one of 3,689 indexed
free cases. The primary has 178 empty-domain rejections and
3,506 zero-pair rejections; the alternate has 185 and 3,499.
The remaining five in each reach complete fallback with ten
links and zero two-step paths. The audit validates every exact
certificate, its scope, and every shared domain count. No
case was killed or skipped, and no residual survives.

Run `./replay.sh` using Python 3, C++17, Lean 4 and an isolated
workspace TMPDIR. Lean verifies the generic rejection projections,
finite gauge intersections and arithmetic, not the incidence
arguments or large finite enumerations. Both complete computation
circuits are reproduced by the replay.

In this repository the two large reference logs are stored losslessly as split
base64/gzip source data. Run `sh replay.sh` to reconstruct and check the
original packet in a fresh temporary directory, then rerun the finite search.
The single-matching loop profile is handled by the
[sibling packet](../pp12-k6-fixed-color-transposition-matching/README.md).
Together they exclude all eleven-color-fixing local involutions, not the
involutions that permute colors or the existence of the plane.
