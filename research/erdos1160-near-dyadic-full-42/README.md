# Exponent 42: complete near-dyadic comparison

For $g(n)$ the number of group isomorphism classes of order $n$, [the full finite proof](proof.md) gives $g(3\cdot2^{42})<g(2^{44})$. This extends the range through [exponent 41](../erdos1160-near-dyadic-full-41/README.md) to all 43 exponents $0\le a\le42$. A degree-64 fixed-coset analysis and central stem multiplier bound fund the formerly dominant normal Sylow-2 cases, without assuming an abelian moving quotient. The difficult nonnormal branch is counted separately, with exact overlap checks on the shared receiver ranks.

Run `sh run-cold-check.sh` with Python 3 and standard shell/hash tools. The weight/control receipts are pinned; additional per-bin diagnostics are permitted. No end-to-end Lean, whole conjecture, or statement for $a\ge43$.
