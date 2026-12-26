# Actual thin-poset transfers need not admit any TP2 ordering

A natural attempt to generalize the exact two-state corridor algorithm is to order all cut states so that long transition matrices are TP2: every two-by-two minor is nonnegative. This would make every likelihood ratio monotone along that common order. The following actual poset, with at most four incomparable neighbors per element, produces a strictly positive long transfer matrix that cannot be made TP2 by *any* independent ordering of its rows and columns. This is separate from the abstract undecidability construction for general stochastic matrices; no realization of that construction by posets is asserted.

Number the 14 elements 0,…,13. The predecessor masks in base 10 are
```
0, 1, 0, 5, 3, 15, 15, 31, 63, 127, 255, 511, 1023, 2047 .
```
Bit i in the mask of j means i<j. The transitivity and incomparability degree are checked directly. At cuts k=5 and l=13 choose row ideals of masks 31,47,79 and column ideals of masks 8191,12287,14335. Each row is a subset of every chosen column; all the ideals have the stated sizes. Gap l−k=8 is twice the maximum incomparability degree, so the positive mixing regime is already in force.

Let M_{ab} count saturated chains from row ideal a to column ideal b, equivalently linear extensions on the eight added elements. Exact path counts are
```
         A    B    C
 row 0  268  181  139
 row 1  181  119   92
 row 2  139   92   74
```
For any two rows placed in that order in a positive TP2 matrix, their coordinatewise ratio (earlier row divided by later row) must be monotone along the column order: cross-multiplying a positive two-by-two minor gives the appropriate inequality, with the direction reversed if the row order is reversed. Thus the **middle column of a triple** must be the middle of the three distinct ratios for every row pair, regardless of which row comes first.

For rows 0 and 1, the increasing ratio order is A,C,B (adjacent cross products differ by −503 and −111); for rows 0 and 2, it is C,A,B (differences −511 and −503). The required middle columns differ. Thus no ordering works, even on this three-by-three submatrix, and no ordering works for the full cut kernel. Conditioned transition probabilities differ from this path-count matrix by positive row and column scalings (divide by the number of remaining extensions at the row, multiply by that at the column). These scalings preserve both middle columns, so stochastic normalization does not help.

Run `node check-thin-poset-no-tp2.js` for a direct enumeration of the nine eight-element segments plus literal checks of the four cross-products. This obstruction only excludes TP2 approaches requiring a single total ordering of the boundary states, not lattice-based inequalities or other poset structure. It is not a counterexample to the one-third/two-thirds conjecture.

The predecessor relation, degree bound, ideal data, all nine transfer counts, and strict arithmetic comparisons are also kernel-checked in [ThinPosetNonTP2.lean](ThinPosetNonTP2.lean) with Lean 4.36.0, using `by decide`. The relation, ideals, degree and count checks use only `propext`; the numerical obstruction inequalities are axiom-free. The general step from the incompatible ratio middles to failure of TP2 is the short written proof above.
