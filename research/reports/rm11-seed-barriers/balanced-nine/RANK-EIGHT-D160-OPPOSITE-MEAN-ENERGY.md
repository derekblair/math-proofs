# An exact mean-energy cut for the last three-flip replay

This is an additional necessary condition for the unresolved fifteen-site branch, not its exclusion. It is distinct from the energy of the whole opposite row already used by the checker.

In a fixed rank-six radical half, the index of the highest set bit of the radical separates the 64 representatives in the dual variable. Drop that bit from a spatial point in the fixed affine half. The radical equation determines the dropped bit uniquely, so the 64 spatial points correspond to the six-bit cube. Restricted to the dual representatives, their signs are exactly the six-bit Walsh characters. The sign correction multiplying each mean can vary with the dual index and cancels after squaring.

Fix the special paired or blank positions first. For the remaining ordinary subset choice, a candidate with centered value zero has base root coefficient of magnitude one and its update only changes the sign. A candidate with nonzero centered value that is not already a correction has base root coefficient zero and its update adds a coefficient of magnitude two. If the subset selects C candidates of the second kind, the sum of the 64 squared normalized means is therefore **base energy + 256 C**. This holds before the opposite palette or occupancy tests.

In the branch search, each dual mean has a finite set of permitted values. Sum the minima and maxima of their squares. If that interval misses all values of the form `base + 256 C` for the remaining allowable C, the branch is impossible. The C bounds come from the exact remaining subset size, selected ordinary count and allowable correction count. The implementation also permits an independent partition into fixed binary prefixes of the zero-centered candidates. Prefix runs do not create additional local configurations.

* [Lean proof of the integer Walsh identity](../../../../lean/Mathproofs/BalancedNine/MeanEnergy.lean). The Boolean-cube orthogonality, coefficient update and sign invariance all pass strict Lean 4.35.0 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. [Actual axiom output](../../../../lean/Mathproofs/BalancedNine/verify-mean-energy.log). The adapter from the C++ arrays to the cube and the C++ enumerator are not formalized.
* Independent arithmetic test: 600 random seven-bit radical halves, with signed unit changes, new magnitude-two terms and fixed special coefficients, matched the exact square identity against explicit integer Walsh sums.
* [Experimental implementation](exploratory/rank-eight-d160-small-flip-size16-mean-prefix.cpp). The remaining opposite case is still being checked. No speed or new branch-exclusion claim.

```bash
g++ -O3 -std=c++20 rank-eight-d160-small-flip-size16-mean-prefix.cpp -o /tmp/rm9-mean-prefix
for i in {0..15}; do
  R7_OPP_NPRE=4 R7_OPP_BPRE="$i" R7_POS_QTY=1 R7_POS_TOTAL=24 R7_POS_INDEX=22 \
    /tmp/rm9-mean-prefix 3 2 11 21 1 1 0 38 1 58 1 78 1 88 1 107 1
done
```
