# Fourteen local corrections are excluded in rank-six class 1

This is a case exclusion within the 25-point, affine-rank-eight,
weight-136, distance-158 branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
It is not an end-to-end Lean proof or an exclusion of the whole class.
The [twelve-correction case](RANK-EIGHT-D158-M25-RANK-SIX-CLASS-ONE-TWELVE-EXCLUDED.md)
was excluded separately.

There are 53 normalized radical slots at count 14. Four fail the
prior joint moment test. Of the remaining 49, one is transverse
and 48 are interior. The transverse slot has 8,244,288 scalar
palette joins, and none meets the necessary signed Walsh mass.
For the interior slots, 927,274 tangent joins reduce to 60,984
seeds after the checks on the omitted zero pairs.

For an interior radical, the two physical positions over
each lower six-bit word belong to the same half. A fibre net of
+1 or -1 must occupy exactly one position. An affine shear of
bit 6 by the lower six bits preserves both the chart and the
radical half. Choose independent affine evaluation vectors from
those singleton fibres and set their occupied bit 6 values to
zero. This leaves at least one representative of every feasible
assignment. Enumerating the remaining choices gives 10,017,792
lifts; the product of four fibre-count polynomials checks the
enumeration count for each seed. Exactly 529,200 meet the
full scalar palette, 377,064 have quadratic phase rank six,
and 131,112 also satisfy the signed pins.

The opposite checker tests the entire unquotiented bank:
134,784 admissible quota calls across 131,112 pins, with no
survivors. Both its plain and optimized configurations agree.
An independent script recomputes every quota count and checks
256 sampled pins directly by Walsh transform. The exclusion
does not rely on an orbit quotient of the final pin bank.

Base64-decode the [replay archive](m25-r6-j1-fourteen.b64),
gzip SHA-256
`6570dca40a16fcd9354f642461157a8dcb5861a2aeecd75b78a805b5ed0272c4`.
Run `bash replay-k14.sh` after extraction to regenerate the
projected computations, physical lifts and both opposite replays.
The prior reports and archives justify the upstream reductions.
