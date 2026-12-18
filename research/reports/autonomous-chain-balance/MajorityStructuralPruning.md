# Structural pruning rules for the coupled suffix-cone search

Scope: this document supplies the mathematical proof of the two `structural(w)` tests in `grouped-enhanced-cone-replay.cjs`, at the independent-audit head 73e659c54c63ba3864f29a320a5ce2e0daad6b36. It neither changes that head nor claims a new 1/3–2/3 theorem. Quagmire's independent D5 tree does not rely on these rules, and its extra certificate bundle remains held pending Derek's authorization.

## Natural majority order and blockers

Suppose a finite nonchain poset were a strict counterexample: every incomparable pair has one direction with probability >2/3, and the opposite with probability <1/3. Orient comparable pairs in their forced direction. A directed triangle is impossible, since any linear extension must violate at least one of its three cyclic comparisons, but the three failure probabilities sum to <1. Hence the majority tournament is transitive; label its vertices in majority order. This is a natural labelling of the poset.

For incomparable labels i<j, define

- A = Pred(j) minus Pred(i);
- B = Succ(i) minus Succ(j).

An extension in which i precedes j remains legal after transposing the ranks of i and j if every predecessor of j lies before i and every successor of i lies after j. Indeed, every other pair is unaffected; these are the only possible lost order relations because j moves earlier and i moves later. The transposition is an involution and therefore gives an injection from the good forward extensions into reverse extensions.

### Rule 1: A and B both empty

Every forward extension is good. Forward count is >2E/3 and the reverse count is <E/3, so the injection is impossible.

### Rule 2: adjacent majority labels i+1=j, at most one extreme blocker

Let Amax denote the maximal members of A in the actual poset, and Bmin the minimal members of B. If |Amax|+|Bmin|≤1, either Rule 1 applies or one of the following holds.

**Unique maximal predecessor blocker z.** B is empty and A has unique maximal z. Every member of A is z or precedes z, by finiteness and maximality. Since z<j in the poset, z precedes j in the majority order. Because i and j are adjacent labels and z≠i (i and j are incomparable), z<i. Also z is incomparable to i: z<i in the poset contradicts membership in A; i<z in the poset would put i<j by transitivity. Thus the event i precedes z has probability <1/3. Outside that event every forward extension has z before i, and all predecessors of j precede i. Every successor of i follows j because B is empty. At least F−Bad > 2E/3−E/3=E/3 good forward extensions inject into fewer than E/3 reverse extensions, contradiction.

**Unique minimal successor blocker z.** Dual: A empty, every member of B is z or follows z, z>j in the majority order, and z incomparable to j. Outside the event z precedes j (probability <1/3), every forward extension can be swapped. The same count contradiction applies.

Because the search scans i,j within the prefix and knows their forward incomparability masks, A is determined by earlier labels and B by the masks for i,j. The degree-derived maximum possible incomparable label distance is b=2D−1; labels later than j+b are comparable to both and cannot appear in B. Thus the `cmp` evaluation of A/B and their extrema holds for every valid completion of the prefix. A future bit referring to a nonexistent vertex would itself rule out that completion. The code's adjacency requirement in Rule 2 is essential for the majority order of z relative to i or j; Rule 1 needs no adjacency.

## Lean verification

`MajorityStructuralPruning.lean` defines the legal swap of rank equivalences, proves its involution, counts its injection on the exact legal rank roster with `Finset.card_le_card_of_injOn`, and proves predecessor_rule, successor_rule and no_blocker_rule. It also proves forward_reverse_partition from the membership definitions. The final per-rule hypotheses explicitly include the actual complete legal roster and rank-event counts. The elementary poset reasoning above converts the computed maximal/minimal blocker sets into those hypotheses. This conversion and the majority-tournament reduction remain written proof, not a kernel verification of the entire prefix program or the unrestricted conjecture.

Exact Lean 4.34.1 replay passed. All twelve audited declarations have only standard axioms; no sorry/admit/native_decide. Independent review requested. D5 is already covered by Peczarski 2008; no new solved-problem claim.
