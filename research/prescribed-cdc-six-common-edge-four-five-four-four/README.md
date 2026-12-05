# A single common edge: overlapping (4,4) versus overlapping (4,5)

In the established robust six-mark tree reduction, this excludes
single-common-edge endpoint pairs with supports (4,4) overlapping by
two and (4,5) overlapping by three, respectively. The free five-arm
may be thin or rich at arbitrary depth. All four exteriors have proper
support and both endpoint unions contain all six labels, so the common
intersection is exactly the chosen edge. With the earlier complete
type-pair packets this removes the last single-common-edge geometry
having at most one five-support exterior. It does not cover arbitrary
larger cores or all geometries with two or more five-support exteriors.

Normalize the (4,5) supports to 15 and 62. The 45 unordered pairs of
4-supports with union 63 yield eight relative geometries under the
S3×S2 stabilizer: (15,51), (15,54), (23,43), (23,46), (23,57),
(23,58), (30,51), (51,60). Ordinary Lean checks exact coverage and orbit
separation. Known profiles come from the verified four-mark catalogue;
any actual pure-pair period is eliminated by the proved robust
five-mark merge-and-restore theorem.

## Monotone reduction and exact inverse

Each known four-arm contains one selected color-minimal stencil from
201 possibilities, with dominated paired upper cuts. The exact
selection and cap dominance are checked on all original known profiles.
Compile actual opposite colors including both orientations, and reuse
the exact inverse atoms for the 64 possible old four-arm load codes.
The missing five-arm in a noflow quartet must be contained in the
complement of the available atoms and their old tau conjugate. For each
cut 2m+x enforce both placements x of omitted mark 0 with the clipped
paired product. The four-arm sees the low four bits and the free
five-arm sees m. Use the precomputed exact paired-cut demands and
the known scalar projection necessary conditions.

Check all 64,964,808 coarse known triples. There are 10,225,671
locally eligible records with 40,458 distinct inverse masks. In the
thin family, every literal full five-support profile contains a
member of the verified 17,595 literal minimal five-stencil catalogue.
The exact subset trie stores mandatory bits at every node and a
partition of its candidate stencil indices. A missing mandatory bit
eliminates the entire node; at a split, an absent split bit makes
its requiring child impossible. There is no approximation. All
8,194 independent linear mask tests agree on their selected targets;
ordinary Lean proves the union, mandatory-point and transport lemmas.

## Thin exact terminal

Only 52 raw coarse known-arm rows, in 41 labelled or 19 normalized
inverse masks, even contain a five-stencil. Restore all literal
five-arm candidates for these masks. Simultaneous label and paired-cap
transport is exact: 1,194,460 adjacent-transposition profile/cap
checks exhaustively verify the complete 298,615-member literal
unknown-five family. Of 108 literal color containments, 106 are
coarse cut candidates. Restore their actual three known four-arm
owners and check the exact literal colors and cuts again.
This examines 17,265,750 actual known triples and 6,202,434 precise
literal-five probes. None of 620 exact color containments passes cuts.
The lazy same-paired-cut rule agrees with computing the complete
demand for all 620; Lean provides its monotonic local justification.
Completeness of the unknown-five lower stencil family is reconstructed
from the same separately verified rooted catalogue during replay.

## Arbitrary-depth rich terminal

The initial 2,060 literal rich-envelope masks normalize to 987
roots and 1,194 states in the previously verified arbitrary-depth
one-rich-child backward closure. Across 359,246,139 terminal birth
comparisons, there is not even one color containment. Thus no rich
coarse mask can survive and no exact known-arm restoration is needed
for the ruled-out rich branch.

Independent literal controls reconstruct both physical orientations,
all 31 cut caps, exact inverse masks and all 16 demand codes for
1,024 actual known triples, 128 per relative geometry. They verify
both shared-atom and paired-cut-lookup outputs. The standalone
arithmetic also checks all 110,808 demand-table entries against
direct capacity arithmetic. Ordinary Lean checks local algebra and
support geometry; the outer exact finite calculation is not a single
kernel graph theorem.

Use `./replay.sh ROOTED_FIVE_CATALOGUE ROOTED_FOUR_CATALOGUE` with C++20,
Python, gzip and Lean 4.27. Both prior rooted inputs are pinned. The
thin raw stream is compressed in transit and hash-checked uncompressed.
No separate reduced-cache or generated binary is needed.
