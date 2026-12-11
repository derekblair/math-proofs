# Rank-five class 5 fails by a four-fibre linear identity

This closes a second local class in the
[25-point signed eight-cut atlas](RANK-EIGHT-D158-M25-SIGNED-EIGHT-CUT-ATLAS.md).
It concerns the weight-136, affine-rank-eight, distance-158 reduction
of the balanced nonlinearity problem, not the whole conjecture.

For the recentered class 5, among nonzero short Walsh coefficients
there are four of absolute value 16, twelve of absolute value 24,
and four of absolute value 40. The palette bounds their contributions
A*T below by 32, 48, and 400, respectively. Their sum is 2,304,
already the entire cross-sum allowance 128·18. Equality therefore
forces k=18, q=0 and fixes every coefficient T at a nonzero A:
it has the sign of A, magnitude 2 for |A| in {16,24}, and
magnitude 10 for |A|=40.

The four spatial fibres 0,4,8,16 have centered value zero.
Since q=0, every inverse correction value in these fibres is zero.
The fixed part of their unnormalized inverse row is
(16,−16,16,16). The remaining tangent frequencies are
{8,9,10,11}, {16,17,18,19}, and {28,29,30,31}: each group has
a constant sign column across the four fibres. If a,b,c are
the sums of the free correction coefficients in these groups,
the four inverse equations are
`16+a+b+c=0`, `−16+a+b−c=0`,
`16−a+b−c=0`, and `16+a−b−c=0`.
Subtract the second from the sum of the others: the free columns
cancel, leaving 64=0. No integrality or size condition on the
free coefficients is needed for the contradiction.

Lean 4.34.1 verifies the scalar palette and saturation lemmas and
the four-equation contradiction, with standard axioms only. The
chart coordinates and their derivation are external to those
lemmas. As checks, a direct sweep of all 16,777,216 possible free
Walsh rows and an independent exact meet on the four forbidden
fibres both return zero feasible projected rows.
