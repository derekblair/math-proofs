# Fifteen flips force nine-site directions with at most one collapsed pair

This narrows the remaining fifteen-flip branch of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4) at half-distance 160. The proof uses a short integer certificate and a separate parity argument. It is not a branch exclusion or a Lean proof.

Earlier arguments force at least 51 nine-site directions and show that all these sides have full affine rank. The [residual certificate](RANK-EIGHT-D160-FIFTEEN-FLIP-RESIDUAL-NINE-COUNT.md) leaves seven distributions for the full code and two for the sixteen-site residual. There is also an exact distribution on the nine-site side: its dimension-eight affine evaluation code is the even-parity constraint on the support of its unique affine relation. For relation length 4, 6 or 8, the complementary weight counts on 1–4 are respectively (5,16,40,66), (3,18,46,60), and (1,28,28,70).

For each nonconstant direction in the common seven-coordinate hyperplane, record the smaller weights q in the sixteen-site residual and j in the nine-site side. Its two extensions contribute smaller weights x,y by folding q+j and q+9−j at 25. Thus the multiset of these columns must have all three exact marginals: the large side, the small side, and the full code with the distinguished nine removed. The replay verifies three integer linear inequalities on every allowed column. They leave eight combinations out of 42, with the following possibilities:

| Number of nine-site directions | Allowed relation lengths |
|---:|:---|
|51|8 only|
|55|4, 6, or 8|
|59|4 or 6|

Let z be the XOR of all 25 spectral sites. It lies in each odd smaller half's defining hyperplane, and in no even smaller half's defining hyperplane, because evaluating a character's linear bit on z gives the parity of its occurrences among the 25 sites. If z were a spectral site, puncturing it would give an even dimension-nine affine evaluation code on 24 distinct sites. Dimension cannot fall: a dimension drop would separate z from every other point, violating minimum weight nine. Its folded counts at weights 8, 10 and 12 would be a9, a10+a11 and a12. But each of the three surviving full distributions then gives square-imbalance sum 6,080, whereas the exact second moment for 24 distinct sites is 5,568. Hence z is not a spectral site.

In the 51-direction case every nine-site side has relation length eight. Each has a unique coloop and thus lies in a [line of three nine-site directions](RANK-EIGHT-D160-FIFTEEN-FLIP-NINE-SITE-RANK.md). The four spectral cells of that line have sizes 1,8,8,8. The singleton is a coloop in each of the three smaller sides. The other eight sites of each side form its relation circuit and have XOR zero. Consequently z equals the singleton site, contradicting the puncture argument. This eliminates 51.

There are therefore at least 55 nine-site directions. With 105 unordered flip pairs in total, at most 52 directions can have two or more pairs. At least three nine-site directions have at most one pair, and it suffices to handle that cap. The half-distance bound is still 160.

```bash
python3 exploratory/rank-eight-d160-w15-coupled-residual.py
```
