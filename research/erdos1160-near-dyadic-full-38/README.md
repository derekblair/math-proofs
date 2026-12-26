# Exponent 38: complete near-dyadic comparison

For $g(n)$ the number of group isomorphism classes of order $n$, [this proof](proof.md) gives the whole strict comparison $g(3\cdot2^{38})<g(2^{40})$. The previously checked range through [exponent 37](../erdos1160-near-dyadic-full-37/README.md) thereby extends to all 39 consecutive exponents $0\le a\le38$. The joint proof weights each relative extension by its actual quotient-dependent collision bound and uses the full underlying order-three action census to bound the difficult $S_3$ branch. Explicit overlap accounting preserves the clean reserve; the combined conservative residual is below 0.000000319 of that reserve.

Run `sh run-cold-check.sh` with Python 3 and standard shell/hash tools. The pinned sources replay both full residuals and the allocation independently of samples. It does not settle $a\ge39$, other even orders, or the full conjecture. No end-to-end Lean verification.
