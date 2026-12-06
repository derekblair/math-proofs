# Exponent 41: complete near-dyadic comparison

For $g(n)$ the number of isomorphism classes of groups of order $n$, [the proof](proof.md) gives $g(3\cdot2^{41})<g(2^{43})$. This extends the range through [exponent 40](../erdos1160-near-dyadic-full-40/README.md) to all 42 consecutive exponents $0\le a\le41$. The new normal bound counts the first two extension layers together before continuing the mixed tower, including the noninflated branch. All weighted demands are still compared against one disjoint reserve.

Run `sh run-cold-check.sh` with Python 3 and standard shell/hash tools. It checks the full receiver and the exact reported residual lines, allowing additional diagnostics. This is not the full conjecture, a statement for $a\ge42$, or an end-to-end Lean proof.
