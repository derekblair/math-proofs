# Original robust rare-zero corrections for contaminated sisters

This packet supplies two complementary exact certificates for the literal
two-choice and ordinary-majority nonzero rare profiles. They work on the
actual physical tree after absorbing the complete rare-bearing sister
pendant and its completely rare-free ordinary sister. They allow arbitrary
balanced ordinary target coordinates with rare coordinate zero.

* [Exactly two total sisters](exactly-two/README.md): both adjacent and
  disjoint omitted ordinary pairs. Two independent exact backends agree on
  the certified tables, covering 338,204,160 direct contexts and 61,931,520
  rank-only contexts after their stated normalizations.
* [Exactly three total sisters](exactly-three-disjoint/README.md): disjoint
  omitted ordinary pairs. Both engines agree on all 1,890 probabilities;
  the maximal bad mass is 5/8, below the actual rare-success bound 21/32.

These complement the [rare-majority full-menu
case](../prescribed-cdc-rare-majority-sister-full-menu/README.md).
Together, for an isolated original robust zero obstruction, the only
remaining contaminated-sister branch has exactly three total sisters,
the literal-pair or ordinary-majority profile, and adjacent omitted
ordinary pairs. There are still separate unresolved six-mark signature and
general tree cases. This is not a claim that 13 of 15 signatures are closed.

Run each sibling shell replay with C++20 and ordinary Lean. Root-local cold
replays of both frozen archives passed without reusing generated tables.
Lean checks local witnesses or arithmetic, not the entire computations or
physical graph reductions. See the respective proofs for exact scope.
