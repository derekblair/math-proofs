# Sumner at every order for the five-internal-vertex fork core

Every oriented tree whose internal core is the five-vertex tree with arms of lengths 2,1,1 satisfies the Sumner bound 2n−2, for every n.

One-sided exterior leaf orientations follow from the signed rank-wing theorem (and the Ceroi–Havet six-seat capacity of the fork), because the three peripheral internal vertices must carry at least one original leaf. For mixed exterior signs, use the scoped symbolic proof and the following disjoint residual coverage:
- 6,680 of 6,784 mixed signed support codes close irrespective of their positive bundle multiplicities by width 5 or 6.
- The other 104 support codes split into 2,544 signatures capped at 2; 2,440 close with at most one literal in-window leaf on widths 5 or 6.
- In the 104 surviving signatures, the 24 without an extra bundle are closed analytically in PROOF.md.
- The 32 with one incoming extra bundle on the subdivision are closed in incoming-subdivision.md.
- The 32 with one outgoing extra bundle on the source-side subdivision are closed in outgoing-extensions.md, with its skewed comparison in outgoing-skew.md.
- The 16 with one outgoing extra bundle at the branching center are all closed in outgoing-center-final.md.

No later steps need a model of width greater than six. This concludes the fork core, not the remaining five-internal-vertex star core. No priority claim or Lean proof is made. The companion finite replay tests the exact 6,784/2,544 classification and literal 104 final roster; its last diagnostic lines listing not-yet-closed categories describe the older prefix before applying the four independent analytic closures. They are not tournament counterexamples.

Independent literature starting points: Ceroi–Havet, “Trees with three leaves are (n+1)-unavoidable” (https://www.sciencedirect.com/science/article/pii/S0166218X03003664); Reid–Wormald (catalogue https://research.monash.edu/en/publications/embedding-oriented-n-trees-in-tournaments/; scope attributed in https://perso.ens-lyon.fr/stephan.thomasse/liste/median.pdf). The earlier four-core theorem is the exact new proper-branch capacity premise, not assumed here for five-core objects.

Alternate cold replay: run bash replay-cold.sh. It independently generates every model by subset optimization over every labeled word, then eliminates descending-order sorting entirely by a cumulative credit histogram test. This verifies both exact ledgers using different model generation and side-deadline arithmetic. The outer injection enumeration is shared, and the five analytic conclusions are validated by their proofs, not by computer. One worker and a separate 30-second cap per process.
