# A single common edge: disjoint (3,3) versus overlapping (4,5)

In the established robust six-mark tree reduction, suppose a common
edge's exterior supports are a disjoint (3,3) partition on one end
and (4,5) overlapping in three marks on the other. Then no
noflow instance of this shape survives, at arbitrary depth and for
any thin or rich five-supported profile. Each endpoint union is all
six marks and each exterior arm is proper, so the common intersection
is exactly this edge. Other one-edge geometries and longer cores are
not asserted.

Normalize the overlapping end to supports 15 and 62. Up to swapping
the opposing triples, its selected triple contains mark 0. Under the
S3×S2 stabilizer it meets the three shared labels {1,2,3} in 0, 1,
or 2 marks, giving masks 49, 19, 7, respectively. Ordinary Lean
checks exact exhaustiveness and pairwise distinctness.

The exact rooted four-mark catalogue supplies 58 literal non-pure-K
profiles at support three and 9,011 at support four. Any pure-pair
period in an actual branch would solve the original graph using the
proved robust five-mark merge-and-restore theorem. The structural
monotone first screen uses six and 201 selected color minima,
respectively, with verified larger independent paired cut envelopes
for each original. All actual small profiles are restored as needed.

## Exact five-arm inverse

For each fixed known endpoint and rooted four-support arm, test
every old five-arm load against the other endpoint's complete
physical profile, with both palette orientations. A noflow unknown
five-arm must be contained in the unmatched set and its old tau
image. At the refined stage, tabulate matchable loads for each of
64 literal old-four load codes and pre-union its old tau counterpart.
The required inverse is the complement of the union of these
matchable rows over the actual old-four profile; no approximation
is introduced by this shared Boolean calculation. Direct inverse
and atom-union results are compared in the literal fixtures.

For each cut 2m+x, where x is the side of mark 0 absent from the
five-arm, its local cut is m, and the four-arm sees low four bits.
Enumerate possible paired old-five boundary costs and test both x
choices with the exact paired product; return the dual capacity
demands (4-a,4-b). Scalar projection uses the previously proved exact
two-terminal upper-cut rule. This imposes only necessary conditions,
so using per-cut upper envelopes throughout is conservative.

## Exact terminals

- Thin: the coarse inversion leaves 462, 343 and 682 possible
  literal old-five rows per relative support class. Restore exact
  3/3/4 profile cohorts for these roots. Test 2,206,032 actual
  known-arm triples and 20,497,938 precise literal five-profile
  probes. All 153,075 actual color containments fail paired cuts.
- Rich: 621 coarse literal targets normalize to 242 roots and
  generate 554 states of the verified one-rich-child reverse
  construction. Mark every terminal admitting even a relaxed cut
  and follow all reverse color edges irrespective of edge cut
  feasibility. Eleven canonical coarse root masks remain.
  Restore every exact 3/3/4 owner tuple at these roots. The precise
  165 literal targets normalize to 78 roots and grow to 129 states.
  All 155,273,720 exact terminal birth comparisons give only 19
  color containments, none cut-compatible.
- Controls: independent Python reconstructs both full physical
  orientations, all 31 cuts, exact inverse masks and all demands
  for 384 literal support triples, 128 per geometry. The independent
  direct/atom comparison is also exact on every tested fixture.

Use `./replay.sh ROOTED_FIVE_CATALOGUE ROOTED_FOUR_CATALOGUE [HASHED_CACHE]`,
C++20 and Lean 4.27. Both finite input catalogues are pinned; the
optional cache supplies lower five-arm masks and cap envelopes, which
the no-cache route regenerates. Ordinary Lean checks geometry and
previous exact reverse-cut arithmetic. The outer finite terminal
calculation is not one single kernel graph theorem.
