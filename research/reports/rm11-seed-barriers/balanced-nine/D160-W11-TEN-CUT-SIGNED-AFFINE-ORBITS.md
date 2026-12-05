# A signed affine quotient excludes the weight-71 ten-site group

In the [rank-nine ten-site reduction](D160-W11-RANK-NINE-FORCES-LOW-PAIR-TEN-CUT.md) for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), the group with eleven local corrections, centered weight 71, and extras 63 and 95 both positive is impossible. Eleven local corrections use all available corrections, so this group has no collapsed pair. This is an exact computational exclusion, not a Lean proof or a resolution of the eleven-correction case.

## Signed symmetry

Write the signed spatial affine change as

`F(x) = s + Mx,   c(x) = gamma (-1)^(t·x)`.

If a transformed vector satisfies `b'(F(x)) = c(x)b(x)`, its Walsh transform at y is `gamma (-1)^(s·y) H(b)(M^T y+t)`. Thus the simultaneous signed coordinate change in both halves preserves the centered-vector relation, the signed spectral palette, the ten-site cut, ambient spectral min-cut condition, correction count and rank, and collapsed pair count. It is invertible. On the fixed half, the program directly verifies `a(F(x)) = c(x)a(x)` at all 128 sites; it separately verifies affine form and bijectivity. Ordinary correction signs are pinned by a; for centered-zero corrections the sign is included in the orbit key. Therefore a complete search from one signed correction representative covers the other members of that orbit. No cached result crosses a process boundary.

For the outer search, use only maps preserving the relative sign at the selected Walsh peak: `c(x) chi_peak(F(x)) = chi_peak(x)`. Both sides are affine characters, so equality at zero and the seven coordinate vectors certifies equality everywhere. Positive placements are considered up to this stabilizer. In the negative-subset recursion, retain only maps preserving the positive placement and, at the current node, the already included and still available negative sites. For a branch position b, the include-b subtree represents every solution meeting its known images under those maps. The exclude subtree may therefore drop all those images. This is an existence reduction, not a count of distinct original placements. Search knobs that arbitrarily pin prefix coordinates or shard positive placements are disabled with this quotient.

## Replay

The weight-71 replay validates 5,760 signed affine maps, of which 960 fix the peak frame. At 1,570 necessary opposite budgets it tests 113 representatives and reuses 1,457 signed-equivalent cases. No opposite mean survives. With the inner signed cache and the positive-placement quotient still enabled but the negative-subset orbit branching disabled, the full same-chart control also reaches zero with the same 113 mean evaluations; it visits 4,643,120 outer nodes instead of 514,144. The already excluded weight-80 chart also stays zero for both pair counts with the new branching enabled. An independent Python check rederives every affine map and signed stabilizer identity and checks the exact Walsh transport on 5,120 coordinates. The replay emits those checks and the terminal zero, rather than treating timeouts as exclusions.

Decode [the exact replay bundle](w11-ten-signed-affine-orbits-1632.tar.gz.b64), unpack it, and run `bash replay.sh` with Python 3 and C++20. The branch still needs other signed groups, other original ranks, and Lean verification.
