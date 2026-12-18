# Coupled signed radical halves exclude two more ten-site cases

Two more signed groups in the [rank-nine ten-site reduction](D160-W11-RANK-NINE-FORCES-LOW-PAIR-TEN-CUT.md) are impossible at half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4). At most one collapsed pair is allowed:

* Ten local corrections, centered weight 92, normalized extras 31 and 103, both positive.
* Eleven local corrections, centered weight 89, normalized extras 28 and 124, respectively negative and positive.

The count-eleven group can have no pair. This is an exact necessary-condition exclusion, not Lean-verified or a closure of the remaining ten-site bank.

## Why the old radical bound can be sharpened

Let X be the signed local correction support, t its XOR, and let B be the polar matrix of the baseline phase obtained from the parity of the negative-term count. The [existing radical identity](RANK-EIGHT-D160-NINE-SITE-RADICAL-CAPACITY.md) gives the XOR of the correction points in the odd half for proposed radical r as Br + t(t·r); the even half then follows by XOR with t. The earlier cardinality-only bound allows a single radical/half possibility in each new group: radical 7 with opposite half 1 for weight 92, and radical 31 with opposite half 0 for weight 89. Both attain the previous upper budget 26. The one-pair weight-92 case fails even that relaxed bound.

Now keep each half's exact number of occupied points, exact number of negative signs, XOR and count of occupied paired positions. Ordinary correction signs are pinned by the nonzero centered coefficient; a paired occupied position has zero centered coefficient and either sign is allowed. A downward subset dynamic program enumerates every possible state exactly. The unsupported half of the phase cannot contain an occupied paired position. Combine complementary half states with the specified total count and negative parity, test the signed palette at frequencies zero and r, and recover the actual half from the difference of those two palette phases. Finally require enough centered zeros in the opposite half after subtracting its ordinary corrections. No coupled state survives for either group.

The C++ implementation uses Walsh-XOR bitsets for each count/sign/pair state. An independently written Python implementation starts from the original cardinality screen and explicitly enumerates tuple-valued half states for each remaining radical. Both reject the two groups. They also agree on the already closed weight-98 group as a control. Partial or timed-out opposite-mean searches do not enter these exclusions.

Decode [the exact replay bundle](w11-ten-radical-halves-1622.tar.gz.b64), unpack and run `bash replay.sh` with Python 3 and C++20. No larger branch or original conjecture is claimed solved.
