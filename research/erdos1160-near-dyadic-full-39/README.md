# Exponent 39: complete near-dyadic comparison

For $g(n)$ the number of group isomorphism classes of order $n$, [this proof](proof.md) gives $g(3\cdot2^{39})<g(2^{41})$. It extends the previously checked consecutive range through [exponent 38](../erdos1160-near-dyadic-full-38/README.md) to all 40 exponents $0\le a\le39$. The new exact bounds use forced images for Jordan partners in relative lifts, and a cohomology-weighted count of the elementary-central quotients. This is a written proof with exact computational controls, not Lean verification, a statement at $a\ge40$, or the full conjecture.

Run `sh run-cold-check.sh` with Python 3 and standard shell/hash tools.
