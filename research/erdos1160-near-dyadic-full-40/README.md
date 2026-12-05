# Exponent 40: complete near-dyadic comparison

For $g(n)$ the number of group isomorphism classes of order $n$, [the full finite proof](proof.md) gives $g(3\cdot2^{40})<g(2^{42})$. The result extends the verified consecutive range through [exponent 39](../erdos1160-near-dyadic-full-39/README.md) to all 41 exponents $0\le a\le40$. The new normal branch bound retains its elementary direct factor through successive fixed and moving cohomological steps. The earlier simultaneous allocation is rechecked; the total conservative demand takes less than 16.681% of the clean reserve.

Run `sh run-cold-check.sh` with Python 3 and standard shell/hash tools. The sealed normal and S3 receipts are excerpts: the wrapper checks each reported line and all final numbers exactly, while allowing extra diagnostics. This is written proof with exact computational verification, not the whole conjecture, a result for $a\ge41$, or end-to-end Lean.
