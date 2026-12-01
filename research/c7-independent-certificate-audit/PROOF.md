# Independent integer audit of a C7 lower bound, and local obstructions

The Shannon capacity of the seven-cycle is still open.
For context, the published
[Polak–Schrijver construction](https://arxiv.org/abs/1808.07438)
gives 367 words in power 5;
[Itty–Rosin–Carstensen–Reichman](https://arxiv.org/abs/2607.21517)
give 134753 words in power 10;
[Buys–Polak–Zuiddam](https://arxiv.org/abs/2607.29681) give
Lean-verified recursive bounds; and [Tandon's preprint](https://arxiv.org/abs/2608.30273)
gives a heterogeneous recursion with dimension 500 and
root about 3.25883262.
[Leo Tang's GitHub certificate](https://github.com/gomyway/c9-shannon-c7-lower-bound-certificate)
reports a stronger dimension-680 bound from these ingredients.
It is a computational certificate rather than a paper or
a full formalization. The independent implementation here
reproduces its exact integer word count M and verifies
`M * 10^(15*680) > 3258838705444608^680`. This verifies the
specific reported lower bound 3.258838705444608 by exact counts;
it is not a new numerical capacity record.

O'Neill–Kirkby's [November 24 author draft](https://charlesponeill.com/maths-releases/seven-cycle-five/seven-cycle-five.pdf)
reports finite-power upper bounds alpha(C7^4)<=112 and
alpha(C7^5)<=392. Such bounds on fixed powers are not <theta
upper bounds on the asymptotic capacity.

## Why the independent counts certify the Tang instance

Use the strong-product confusability relation: two words are
confusable exactly when their per-coordinate cyclic differences
all belong to {-1,0,1}. A five-coordinate word is a base-7
integer. `audit-tang.py` computes this relation directly and
validates the 367-word base code, the 367-word auxiliary set,
the eight private pairs and their transversals. Coordinate
permutations and coordinate reflections are automorphisms by
the definition of confusability. We use the recorded one
(T(a,b,c,d,e)=(2-b,d,a,2-c,e)) mod 7. In dimension 10
we check each of Tandon's eight exchanges independently:
an inserted word is confusable with exactly the designated
removed word in the old code and insertions are pairwise
nonconfusable. The number of resulting codewords outside
the closed confusability neighborhood of the old neutral
auxiliary subset is computed as 27488.

The other auxiliary data represent disjoint unions of
cartesian boxes, with each factor an actual set in five or
ten coordinates. Ten-coordinate factors are stored by first
five-coordinate word and a bit row of allowed second words.
To count |A minus N(B)| for these product-set unions, for
each source box and each factor exact bit arithmetic
partitions its words by the subset of reference factors
whose neighborhoods they meet. A recursive recurrence keeps
only the reference boxes still met in all coordinates seen
so far. At the end a source word remains outside if and
only if its reference-box list is empty. Summing with exact
multiplicities over the disjoint source boxes proves the
needed count. This recurrence and the implementation are
independent of Tang's block checker; the proofs of
independence and disjointness of the Gao and heterogeneous
Gao products are the published/preprint gadget lemmas.

In the heterogeneous step, the original Gao main code and
private transversals are unchanged. Over a right neutral
codebook, substitute the entire independently constructed auxiliary
set from a valid heterogeneous pairing of the same ordered
inputs; the two share the main code and transversals. Over
each side subset, use an automorphic image of a valid Gao
main code, which needs no left-side additional separation.
Thus the integer profiles come from admissible codebooks,
not just fitted numerical coefficients. The implementation
reconstructs C1, C2, C3 and all four nested left-pattern counts
needed in Tang's expression. It checks the literal BPZ rule
and terminal word lists for within-label and cross-label
separation, then composes the cardinalities by the published
BPZ rules. Its output M equals the full 349-digit certificate,
not just a numerical approximation.

## Exact local obstructions (not global upper bounds)

* For the fixed Polak–Schrijver 367-word main code, full
  enumeration of the other base words gives exactly eight
  private pairs. Thus no extra pair is possible without
  changing that main code. With the fixed BPZ auxiliary set,
  enumeration of all 256 ways to split those pairs gives
  precisely two valid complementary transversal orientations,
  interchanged by swapping H and V.
* For that auxiliary set, enumerate all pairwise nonconfusable
  sets of at most four admissible additions whose combined
  conflict set with the current auxiliary set has size at
  most four. Removing any further old words is never better.
  No such exchange improves the lexicographically ordered
  pair (auxiliary size, neutral size) = (367,322). This is
  only a local result for that objective, not an assertion
  that another auxiliary set cannot improve downstream.
* For Tang's terminal K4a and its actual cardinality vector,
  enumerate every one- and two-word addition whose additions
  are mutually separated. Remove precisely their conflicting
  old words. No such exchange gives larger exact weighted
  size; exchanges of more than two additions and alternate
  higher-level structures are not excluded.

## Replay and provenance

Run `python3 audit-tang.py`, then
`python3 local-private.py`, `python3 local-auxiliary.py`, and
`python3 local-terminal.py`. The last uses the profile produced
by the audit. Only original checker code is executed, never
downloaded Python. All data inputs are literals.

* `base_c7.json`: published publicly as Tang's vendored data
  from Tandon's Apache-2.0 package, and whose metadata points to
  [the BPZ formalization](https://github.com/spectra-research/shannon-capacity-lean)
  and credits the underlying Polak–Schrijver code.
* `tang.json`: exact target numerical certificate from
  [Tang's repository](https://github.com/gomyway/c9-shannon-c7-lower-bound-certificate),
  original SHA-256
  `8d55f7465bdedf6b1ea9c4ad3504c1b68c93705500590ff11b6fca66cb9d1f2a`.
* `rules.json`: only mathematical word-list literals from
  Tandon's/BPZ's public code, parsed as restricted AST data
  rather than imported or executed, and independently
  checked for the combinatorial rule conditions.

The certificate's exact arithmetic and these local obstacles
are practical entry points for a search, not claims of
priority, strict asymptotic separation, or a Lean-verified
capacity result.
