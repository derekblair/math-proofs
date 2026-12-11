# Seven-dimensional minimum span is excluded in the 33-site branch

In the weight-136, rank-eight, half-distance-158, 33-site,
minimum-cut-twelve reduction of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
the minimum directions cannot span a seven-dimensional
space. The argument combines written reductions and exact
finite replays. It is not currently Lean-verified and does
not solve the original nonlinearity problem.

The restricted polar form is alternating on a
seven-dimensional space, so its rank is 0, 2, 4 or 6.
All four cases are excluded:

- [Rank zero](RANK-EIGHT-D158-THIRTY-THREE-POINTS-RANK-SEVEN-NONZERO-RESTRICTED-DIGIT.md).
- [Rank two](RANK-EIGHT-D158-RANK-SEVEN-RESTRICTED-POLAR-RANK-TWO-EXCLUSION.md).
- [Rank four](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-NINETEEN-EXCLUSION.md).
  The energy ceiling first gives at most 23 singletons.
  The [23](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-TWENTY-THREE-EXCLUSION.md)
  and [21](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-TWENTY-ONE-EXCLUSION.md)
  checks lower this to 19. Three-zero rigidity and the
  [seven-zero check](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-FIFTEEN-SINGLETON-ORIGIN.md)
  leave only 15, 17 and 19. The
  [origin trade](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-ORIGIN-TRADE.md)
  carries the remaining doubleton-origin cases into
  larger effective reconstructions. The
  [17 check](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-SEVENTEEN-POSITIVE-ORIGINS.md)
  and both 19 checks then exhaust this rank.
- [Rank six](RANK-EIGHT-D158-RANK-SEVEN-POLAR-SIX-EXCLUSION.md).

This closes only the seven-dimensional minimum-span
case under the stated parameters. In particular the
eight-dimensional minimum-span case and other
parameters of the original problem are not decided here.
