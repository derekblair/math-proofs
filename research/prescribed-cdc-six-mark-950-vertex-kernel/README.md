# A conditional 950-vertex kernel for robust six-mark no-flow trees

**Scope.** Conditional on the earlier result that a robust counterexample
can be made monochromatic-cherry-free with at most ten mixed cherries,
there is a robust six-mark no-flow physical tree on at most **950**
vertices if any exists. This does not assert existence or nonexistence,
or a complete prescribed cycle-double-cover theorem.

The internal tree of the physical cubic tree suppresses to at most 18
junctions and 17 shafts: its at most ten leaves are precisely the mixed
cherries, and its other degrees are two or three. Every shaft vertex has
one marked pendant leaf. A certificate subgraph in the marked quotient
consists of the whole interior tree, all cherry pendants, and an
inclusion-minimal subset of shaft pendants keeping terminal mincut
at least four. PROTECTED-72-FULL.md gives the earlier bound and complete
setup; PROTECTED-70.md refines it to at most 70 chosen shaft pendants.
A shaft position is protected exactly when its pendant is chosen.

## Exact anchored replacement

Consider a contiguous block of the shaft, with its finite word
of labels and ordered subsequence of protected labels. Replace by a
strictly shorter word, remarking positions so the new protected
subsequence equals the old one. Keep every edge on the new through
path and only the new protected pendant edges in the cut certificate
within that block. After suppressing degree-two vertices on either
side, the two certificate multigraphs are isomorphic fixing their
boundary nodes and marked vertices. This applies to repeated labels
and to the empty replacement (only if no label was protected).
Thus cuts of size at least four survive. The original color instance
still includes all actual pendants, unprotected or otherwise.

Normalize the incoming nonzero hue to 1 by common palette symmetry.
The exact transfer relation of a block consists of the outgoing hue
and all six pendant XOR sums. At a letter a, with current hue c, choose
a distinct nonzero hue d and add c^d to coordinate a. This generates
all and only proper local assignments. Require the new word's relation
to be included in the old relation. Every flow of the shorter
instance would then extend to the old physical tree with its actual
boundary hues and all six actual marker loads. No-flow survives.
Consequently we may iterate exact anchored replacements until
no eligible block remains; physical size decreases at each step.

## Exhaustive local cutoff for arbitrary initial shaft lengths

We consider all words on at most six letters, using the alphabet of
the old block when searching for a new word. Candidate lengths are
zero through five, and must be strictly shorter than the replaced word.
An extension can be rejected only on a suffix (all blocks ending earlier
were checked when that prefix was generated); test whether the ordered
list of protected suffix labels is a subsequence of a candidate, and
whether the actual transfer relation inclusion holds. Every assignment
of positions as protected is generated, with at most two protected
positions. A common label permutation preserves both tests, so enumerate
normalized words in order of first appearance of the letters. A single
vertex cannot compress to zero because its endpoint hues are distinct,
whereas the empty block transfers only equal endpoint hues. Thus we
need test suffixes of length at least two. Longer words cannot evade
this census: a prefix of an irreducible word is itself irreducible.

The literal walk producer and separate layered-transfer dynamic
program regenerate the same CENSUS.log. The last nonempty layer for
exactly zero, one, or two protected positions is respectively length
nine, eleven, or twelve; no survivors reach length thirteen.
The first enumerator computes word profiles by DFS over literal hue
walks and tests candidates against full endpoint-colour bitsets. The
second generates profile sets by layered DP without enumerating walks,
indexes candidate profiles by each of their protected subsequences,
and separately builds the normalized anchored word layers. Neither
algorithm discards an outgoing hue or compares a canonical projected
colour statistic instead of the full transfer relation.

## Count

Use every third protected vertex on a shaft as a standalone separator.
If the shaft has p=3r+s protected positions, s=0,1,2, there are r
two-anchor intervals of length at most twelve with r separators,
and a final s-anchor interval of length at most 9,11,12 respectively.
This gives at most 13r+9, 13r+11, 13r+12 respectively, each bounded by
floor(13p/3)+9. Summing over at most 17 shafts and at most 70 positions
gives at most floor(13*70/3)+9*17=456 shaft vertices. With 18 junctions
there are at most 474 internal vertices, so at most 2*474+2=950 total.

Run `LEAN=/path/to/lean bash replay.sh`. Ordinary Lean checks the
counting and numerical inequalities, not the full anchored census
or end-to-end cut and rewrite arguments. Both finite census
implementations execute independently and compare to the frozen log.
