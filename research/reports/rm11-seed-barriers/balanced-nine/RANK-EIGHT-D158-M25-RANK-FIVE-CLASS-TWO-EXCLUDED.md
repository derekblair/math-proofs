# The signed rank-five class 2 is excluded at 25 points

This is a case exclusion for [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
in the 25-point, affine-rank-eight, weight-136, distance-158 branch.
It does not settle the 25-point branch or the open problem. Eleven of
the eighteen signed short-side classes in this branch are now
excluded; seven remain. The result uses exact external computation,
not end-to-end Lean verification.

The projected coverage table allows local correction counts 12, 14, 16
and 18 in class 2. The [paired capacity pass](RANK-EIGHT-D158-M25-PAIRED-CAPACITY-CLASS-TWO-EXCLUDED.md)
removes all 254 count-12 slots. The [projected fibre and rank test](RANK-EIGHT-D158-M25-RADICAL-ORBITS-AND-RANK-FIVE-COUNTS.md)
removes count 14. The [previous opposite replay](RANK-EIGHT-D158-M25-RANK-FIVE-CLASS-TWO-EIGHTEEN-EXCLUDED.md)
removes count 18. The present replay excludes the remaining count 16.

At count 16, 124 radical representatives split by q as 20, 40,
64. The joint moment test excludes 47 of them. For the other 77,
the exact fibre joins and omitted-zero-pair checks leave 2,872
projected seeds. The affine gauge from the count-18 report
gives 65,044,992 physical lifts across these seeds. Exactly 839,856
pass the scalar palette, 507,264 reach quadratic phase rank six,
and 59,904 also satisfy the signed-pin equations.

Partition the ordered pin bank into 64 interleaved shards of 936
pins. All 64 shards finished. The opposite mean solver rejects
all 61,824 feasible-quota calls: 384 at quota zero, 1,536 at quota
one, and 59,904 at quota two. An independent Python checker
recomputes every shard's pin coverage and opposite quota count
from the pinned raw bank and half-capacity inequality. Direct
Walsh evaluation separately checks 32 signed pins. These are
coverage and input controls, not an independent implementation
of the entire opposite solver.

To reproduce, concatenate [part 0](m25-r5-class2-sixteen-part-00),
[part 1](m25-r5-class2-sixteen-part-01) and
[part 2](m25-r5-class2-sixteen-part-02), then base64-decode.
The gzip SHA-256 is
`e9111ee05d016695c5cfecd6487073a14bf27643701c3e0a1400cc64a4aed049`.
Extract and run `bash replay-class2-k16.sh` to regenerate the
59,904-pin bank from the projected seeds, replay all shards and
compare their records. The preceding reports and archives cover
the reduction and upstream generation of these seeds. The
immutable pin bank SHA-256 is
`2f57082c32560f99ebd7d31d3f81e2d8e6180625bf2fe13d8fb79bd526bb825f`.
