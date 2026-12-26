# Five fixed matching colors: support and skeleton census

In the unsigned elation-semibiplane reduction for order 12, suppose a
fixed-point-free involution on the underlying K12 one-factorization fixes
five matching colors. The other six colors form three conjugate pairs.
This packet gives an exhaustive structural reduction for that local class.
It does not exclude the five-fixed class or resolve plane existence.

There are 59,640 unordered triples of labeled projected supports.
Quotienting by the six vertex-pair permutations gives 151 orbits, checked
again with Burnside's lemma. The two available endpoint alignments per block
edge rule out 88 orbits. Cycle parity rules out another three. The remaining
60 support orbits give 1,723 normalized invariant-color skeletons. All
such skeletons are counted by two algorithms, with a separate Burnside
check under the support stabilizer. Across them there are 224,128
star-gauged alignment/phase words before the remaining color and
skeleton symmetries. The individual counts are in the two checked logs.

## Cycle-incidence dependency lemma

Let each projected moved pair have a simple spanning 2-factor support.
It cannot use a transposition edge, or both edges of the same physical
alignment, because an edge would be shared with its conjugate. A
block edge used by two moved pairs therefore receives complementary
alignments. If used by three, the assignment is impossible.

Orient any support component cycle. If `t(u)` is the outgoing endpoint bit
for the chosen member of that pair, the alignment on `u → v` is
`x(uv) = 1 + t(u) + t(v)` modulo two. The XOR of the alignment bits
around that cycle is its length modulo two. Conversely, this parity
condition reconstructs all endpoint bits from one starting bit.
Exchanging both members of a pair flips all its starting bits together,
so that a support with `c` cycles gives `c−1` relative phases.

Use one variable per unordered block edge, and complement it for an
edge's second occurrence among moved pairs. Make a graph on cycle rows,
joining two rows whenever their supports use the same block edge. Mark a
row if its cycle has a singly used edge. A binary row relation must be
zero at every marked row and constant along each graph edge. Thus the
unmarked connected components are a basis for all row dependencies.
In such a component every used block edge occurs twice. The parity of
the sum of the cycle lengths is zero, and exactly one of the two
occurrences of every edge is complemented. The corresponding affine
constraint is consistent exactly when that component uses an even
number of distinct block edges.

If there are `C` total cycles, `k` moved pairs, and `b` unmarked
connected components, the consistent rank is `C−b`. There are 15 block
edge variables, including unused edges with their two fixed alignment
occurrences temporarily ordered by skeleton position. The six endpoint
swaps act by cuts and remove five bits by zeroing a fixed star. Cycle
equations are invariant under cuts. There are `C−k` relative phases
before color permutations, so the normalized count at this stage is
`2^(10 − k + b)`. We verify it independently by binary elimination and
literal enumeration of all 1,024 star-zero words for every relevant
support triple, including the parity-inconsistent triples.

## Invariant skeletons and remaining work

Every one of the six transposition loops must belong to exactly one
invariant color. Each invariant color pairs its remaining block vertices,
consuming one unused alignment on each of its matched block edges.
Our first enumeration partitions the loop vertices into even classes,
assigns their invariant matchings, then fills with a nondecreasing
multiset of loop-free matchings. The second enumeration branches on the
rarest remaining loop or block-edge token. They agree on the full
unquotiented set for each support triple, not just the count. Exact
quotienting and an independent Burnside sum agree under the support
stabilizer.

These are structural counts. Nothing here claims that all words have
distinct physical factorizations, that any pass or fail the rooted
quartet constraint, or that the result has been Lean-formalized.

Run `bash replay.sh` with Python 3 and GNU coreutils.
