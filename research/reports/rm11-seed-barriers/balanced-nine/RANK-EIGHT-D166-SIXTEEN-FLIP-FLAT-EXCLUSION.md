# Sixteen flips in an affine 4-flat are impossible at d=166

At half-distance 166 with sixteen flips, m=15 in either
remaining rank-eight quadratic profile of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
The flip set cannot have affine rank four. This is a
purely ternary obstruction; sixteen-flip shapes of larger
rank are not excluded. No full profile or Lean claim.

Translate the alleged flat F to a linear 4-space V and choose
a complementary 4-space W. Use the ternary word h and spectrum
theta of [the small-low argument](RANK-EIGHT-SMALL-LOW-EXCLUSION.md).
The word h(u,v) vanishes exactly when v=0 and otherwise takes
values ±1. The spectrum theta has 15 terms and full affine rank.

For q in V*, let k_q be the size of the block theta(q,-), and
let g_q(v) be its Walsh transform on the W coordinates over F3.
Write B for the number of nonempty blocks. Since 256=1 in F3,
Walsh inversion gives h(u,v)=sum_q g_q(v)(−1)^(q·u).
From h(u,0)=0 for all u, every g_q(0)=0. Thus each nonempty
block has at least two points, and 5≤B≤7 since the projection
of the support must affinely span V*.

For v≠0, Parseval on the inner word h(-,v) over F3 gives
sum_q g_q(v)^2=1, since 16=1 in F3. The sum vanishes at v=0.
Transform on W: for every nonzero difference b, the sum of
theta(x)theta(y) over unordered same-block pairs with x+y=b,
multiplied by 2, is −1. There must be at least fifteen
distinct same-block pair differences.

## Six or seven blocks

Seven blocks have sizes (3,2,2,2,2,2,2), only nine pairs.
The only six-block size list with fifteen or more pairs is
(5,2,2,2,2,2), and then there are exactly fifteen pairs.
Each difference occurs once, so its pair has sign product +1
by the preceding identity. This contradicts the opposite
signs in a two-point block required by g_q(0)=0.

## Five blocks

Five block locations spanning dimension four are an affine
basis. For v≠0 their active subset has cardinality 1 modulo
three, hence one or four. The four-point option would be an
affinely independent signed spectrum, whose inverse always
has a zero: normalize the affine basis and signs to 0 and
three basis vectors with all signs positive, then take exactly
two negative characters. This contradicts h(-,v) being a
sign everywhere. Therefore the supports of the five nonzero
g_q partition the fifteen nonzero positions of W.

A function on W over F3 with k Fourier terms has support
size at least 16/k. Its translates span a k-dimensional
space by the character transform, and the union of supports
of a basis chosen from these translates must cover W.
Cauchy–Schwarz gives total support at least 16·5²/15>15,
contradicting the partition.

Run `python3 rank-eight-d166-sixteen-flat.py` for the block
counts, pair signs and four-point controls.
