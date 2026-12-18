# The rank-six, weight-144 residue is excluded

This excludes one entire residue profile in the reduction for
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/abs/2610.17897).
It is a computer-assisted proof with exact replays, not Lean
verification. The two rank-eight residue profiles, weights
120 and 136, are not decided here.

## The final case

The previous exact exclusions cover deviations through 22
([most recent replay](RANK-SIX-WEIGHT144-TAIL-UPPER-BRANCHES.md)).
The [four-unit obstruction](RANK-SIX-WEIGHT144-BUDGET-FOUR-OBSTRUCTION.md)
excludes deviations 30 and 32.
The [twelve-unit obstruction and tail replays](RANK-SIX-WEIGHT144-BUDGET-TWELVE-OBSTRUCTION.md)
exclude deviations 26 and 28 and all cases at deviation 24
except the zero-flip, sixteen-low full-affine-rank case.

At zero flips, the correction e to the distinguished V row
is supported on exactly 24 points and equals the bent sign
epsilon on its support. The ternary Fourier support of e has
size q at most 16 by the low count. Modulo three, Parseval gives
q≡24≡0, so the only possible nonzero sizes are 3,6,9,12,15.
Here the root is six-dimensional and epsilon is a quadratic
bent sign, not an arbitrary bent sign of higher degree.

Enumerate the small Fourier support first, instead of the
much larger spatial support. Generate all spanning affine
representatives in each possible rank. Normalize its signs to
positive on an affine basis by a signed character, and
enumerate the remaining signs. Affine coordinate transforms
of the frequency table and multiplication by such a character
induce affine changes and affine signs of the inverse table.
They preserve the existence of a quadratic bent extension of
the inverse signs. Over the ternary field the inverse is the
same Walsh transform because 64=1 in that field; taking the
centered representatives recovers the complete integer e.

For every inverse of weight 24, solve the binary linear
equations for a degree-at-most-two sign table agreeing with
it at all nonzero positions. Test every extension for
bentness by its complete integer Walsh transform. Of 172,386
normalized signed spectra, 116 have the correct inverse
weight and 106 admit some quadratic extension. None admits
a bent extension. This eliminates the final case without
any relaxation on the signs.

Run **python3 rank-six-144-weight144-final.py** with a C++20
compiler to reproduce the final exclusion. The linked
replays establish the earlier reductions; the last checker
does not substitute for them.
