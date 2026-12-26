# Erdős #1160: finite index a=45 with the combined μ6 receiver

Apply the a43 marking theorem with b=39, using the normal C and quotient-S3 normalizer Sylow 2 subgroup P as separate source cases. Same chart bound, fixed multiplier and overlap marks. The receiver uses M_d=2^[54+13b+6(d−9)]+2^[13b+7d−1]. There is no assumed split over C in P.

The pinned dyadic lower count for order 2^47 has clean rank31, kernel dimension16, and reserve Y/Z of floor log2 6722. At rank10 share old four and six with factor two. At ranks 11..30 share old four, combined six, and combined eight with factor three for each upper; max of those three multiplied bounds covers their sum. Eight-source ranks 31..39 are charged absolutely. No new claimant uses clean rank31. The prior split-C4 and cyclic disjoint supplies are unchanged.

Defect-four masks use the preceding rank bounds: normal s≤d(C)≤s+4, so keep the receiver mask s=12..26 inside d=10..30; quotient-S3 s−rr≤d(P)≤s+5, so omit only s−rr≥10 and s+5≤30. Defect-six masks are normal s≥11 and S3 s−rr≥11, with base ranks ≥31 paid absolutely. The auxiliary underlying action count skips a whole S3 μ6 cohort only when every rr already satisfies s−rr≥11. Nothing else is omitted.

Exact guarded receiver gives L6431 with derived marks (11,18),(12,20), high-six6169, and combined high-eight6570 (d14=6565,d15=6570). Normal remaining upper is 6600 bits and S3 remaining upper is 6660. The direct simultaneous test 2Z[(1<<6431)+(1<<6600)+(1<<6169)+(1<<6570)+S]<Y passes; the joint ratio floor at scale 10^24 is 102041, so the exact ratio is strictly less than 102042/10^24. Thus g(3·2^45)<g(2^47). This is only this finite comparison; not a Lean formalization or full solution.

Exact guard counts: receiver 54,934,473, normal 195,311,248, S3 256,649,639. Replay receiver against identical pinned low and a39 normal dependencies, then power-audit.py normal-residual.py and s3-residual.py. Join normal transport pieces before digest check. REPLAY.log lists ordered excerpts, not whole diagnostic stdout.
