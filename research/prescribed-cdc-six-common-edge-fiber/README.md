# Fixed pair-merge fiber checks on the disjoint ≤4 endpoint family

This is an exact positive test of the conditional-fiber idea for
the five disjoint single-edge geometry types from the preceding
small-exterior case. It is not a theorem for arbitrary full-support
edges, overlap endpoints, or longer cores.

For a fixed common-edge stem set to 1, a physical six-load profile
is represented by its first five entries. Choose two label indices
i,j, XOR their loads into one entry, and forget j. The resulting
five-mark base has four independent physical values. Each base fiber
has at most four different restorations, indexed by the load of the
forgotten mark. If two profiles have a common base at which their
fiber cardinalities sum to at least five, then they share at least
one complete load. FourFiber.lean verifies the finite pigeonhole
statement by ordinary Lean `decide`.

We evaluate this test on every one of the 7,572,421 original
singleton-cap eligible literal profile pairs. All pass. In fact
a single merge pair may be fixed per geometry, independently of
the profiles. With labels 0..5 and the two selected-side masks:

- 3,5: either (0,1) or (0,2).
- 3,12: either (0,1) or (2,3).
- 3,13: either (2,3) or (4,5).
- 3,7: any of (0,1), (0,2), (1,2), (3,4), (3,5), (4,5).
- 7,11: either (0,1) or (4,5).

The test can store one 256-bit base bitmap at each chosen
threshold rather than the individual four color restorations.
A fixed one-threshold split is uniformly enough in only three of
these geometry cases: 3,5 with (0,1) at thresholds 3+2 or (0,2)
at 2+3; 3,12 with (0,1) at 2+3 or (2,3) at 3+2; and 3,7 with
(0,1) at either 1+4 or 2+3. In the other two geometry cases a
single fixed split doesn't certify the whole original capped
census. Four threshold layers can occupy as many bits as the
earlier 1024-point representation, so no broad acceleration
claim follows from the fixed pair result alone.

For each eliminated uniform split (one of the 60 merge plus
threshold choices), record the first observation where it fails.
The independent Python audit expands six-coordinate physical
loads, computes every one of that observation's 60 threshold
tests by plain dictionaries, confirms the failed test, confirms
actual color intersection, and checks the original singleton
cut envelope gate. It covers 58,58,60,58,60 such observations
respectively. These are negative controls for a proof gate under
conservative caps, not counterexamples to the graph theorem.

Run the source-only replay from adjacent four-mark certificate
shards or pass their exact joined certificate file. The assumed
endpoint profile compiler is exactly the preceding small
disjoint constructor, independently physically checked there.
