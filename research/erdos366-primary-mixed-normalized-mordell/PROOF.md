# A height-unbounded defect exclusion for the original Erdős #366 orientation

**Theorem.** Let n be positive with canonical decompositions n=d a² and n+1=q b³, where d is squarefree and q is cube-free. If n is 2-full and n+1 is 3-full, then d³q²>10⁷. The square and cube multipliers and the endpoints are unrestricted in magnitude. This is a restriction on the original oriented [Erdős #366](https://www.erdosproblems.com/366), not just the narrower pair of 3-full integers. The unrestricted problem remains open.

Here 2-full means every prime dividing the number has exponent at least two, and 3-full analogously means at least three. The canonical valuations give n 2-full iff d|a and n+1 3-full iff rad(q)|b. Consecutiveness implies gcd(d,q)=1. In particular the result implies rad(dq)≥57. To see this, d³q²≤rad(dq)^4 by coprimality and the bounds one and two on defect exponents; 56⁴<10⁷. For example the joint defect support cannot lie in {2,3,5} or {2,3,7}. When q is squarefree the same reasoning sharpens the exponent to three, ruling out all combined supports in {2,3,5,7}, since 210³<10⁷.

## Exact reduction and inverse

Set X=dqb and Y=d²qa. Multiplying q b³ − d a²=1 by d³q² gives Y²=X³−d³q². Conversely, a positive integral point on this curve with dq|X and d²q|Y gives positive integral b=X/(dq) and a=Y/(d²q), and their recovered endpoints differ by one. The exact full tests are then d|a and rad(q)|b. These identities, the exact forward/inverse arithmetic and positivity, and sixth-power-freeness of d³q² are [Lean-verified](lean/README.md). Each prime exponent in d³q² is 2, 3, or 4, so the prime support also uniquely recovers the allocation to d or q.

The mixed Mordell approach itself is not claimed as new. A distinct [IMD computation](https://api.imd.fun/artifacts/2b6296cdb25a1c9237c102cc1bbe379d58016819e9f5c67e18cc7b89bfbd5e0c) uses the full cubic coefficient Q=q·rad(q)³ and constant d³Q², absorbing the upper divisibility into the cubic variable before transfer. In contrast we retain the divisor check at the inverse, reducing the constant by rad(q)⁶ and enabling a different all-height region. The [independent contiguous finite-range sweep](https://github.com/derekblair/math-proofs/pull/167) and [next-range result](https://github.com/derekblair/math-proofs/pull/139) address an endpoint cutoff rather than this defect bound. No overall record or publication-priority claim.

## Verification of the complete finite reduction

Apply the negative-constant part of [Bennett–Ghadermarzi, *Mordell’s equation: a classical approach*, LMS J. Comput. Math. 18 (2015), Table 2](https://doi.org/10.1112/S1461157015000182). Their integral-point catalogue covers exactly the needed constants of magnitude up to 10⁷. The ten official data PDFs come from Bennett's UBC site and are pinned individually by SHA-256 in the verifier; the verifier checks the negative sign only. Each row header is in the right range and strict order; declared multiplicities, raw token coverage and every identity Y²=X³−C are checked exactly. The resulting entire histogram of row sizes agrees with published Table 2, including the 9,165,396 constants with no integral point. The database's mathematical completeness is an input from that publication, not something claimed independently established by this replay.

Two loop orders and independent ways to build rad(q) agree on all 4,563 canonical target constants, of which 1,126 have points and 3,437 are absent in the complete catalog of nonempty rows. All 834,604 nonempty catalog rows and 2,005,197 signed point tokens are checked. Among 3,295 relevant signed points, 1,581 are positive in both coordinates, and 211 pass the two integral inverse divisibilities. Of those, 103 give a 2-full lower term and 21 give a 3-full upper term, but none satisfy both conditions. The two largest one-sided near misses and exact obstructing factorizations are recorded for controls.

## Replay

Install Python 3, curl and Poppler's pdftotext, and allow HTTPS to Bennett's public data host. Then run

```sh
set -eu
sha256sum -c SOURCE.sha256
python3 check.py > replay.new
diff -u REPLAY.log replay.new
```

Public data PDFs are downloaded for the replay, not redistributed here. The Lean transfer is a separate kernel check, not a certification of the catalogue, the Python verifier or the full conjecture.
