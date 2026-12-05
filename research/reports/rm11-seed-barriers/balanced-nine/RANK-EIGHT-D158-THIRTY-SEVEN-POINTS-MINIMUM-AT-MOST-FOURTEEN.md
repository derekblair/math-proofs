# The best minimum distance of a binary self-complementary [37,9] code is 14

The upper bound is a written proof with no distinct-coordinate assumption; a distinct-column code attains it. In particular, it removes minimum cut fifteen from the 37-point, weight-136, rank-eight, distance-158 branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). Values ten through fourteen remain after the [existing lower bound](RANK-EIGHT-D158-THIRTY-FIVE-OR-MORE-POINTS-MINIMUM-AT-LEAST-TEN.md). The original problem is not solved, and this argument has not been checked in Lean.

Suppose a binary linear [37,9] code contains the all-ones word and has minimum distance at least fifteen. Its even subcode E has dimension eight. Every nonzero word in E has weight e in {16,18,20,22}: its complement in the full code has weight at least fifteen too. Let z count coordinates that vanish on E and D count unordered pairs of equal columns of any generator matrix for the full code.

Each nonvanishing coordinate of E contributes 128 to the first moment, so Σe=128(37−z). Character orthogonality on the full code gives the second moment 512(37+2D); complement symmetry halves it on E. Thus Σ(37−2e)²=256(37+2D).

Put p=b₂(e) xor b₁(e), where b₁ and b₂ are the second and third binary weight digits. On the four possible nonzero weights, p is the indicator of e∈{18,20}, and

`(37−2e)² = 4e−39−32p.`

Sum this identity over E except for its zero word. The zero word contributes 37² to the second moment. It follows that wt(p)=28−16(z+D). Because z and D are nonnegative integers, the only possible nonnegative values are 12 and 28.

The polynomial p in the eight generator variables has degree at most four and therefore cannot have positive weight 12. Weight 28 is also impossible for this weight digit by the [divided-square argument and Kasami–Tokura normal forms](RANK-EIGHT-D158-QUARTIC-WEIGHT-DIGIT-RANK.md). Hence the minimum distance is at most fourteen.

The affine evaluation code of a 37-point set of affine rank eight is a self-complementary binary [37,9] code. The distance bound is precisely an upper bound on the smallest side of a nonconstant affine cut. It does not assert that an eligible spectrum with a fourteen-cut exists.

## A distance-fourteen witness

Interpret each of the following integers as an eight-bit point:

```
1 5 9 11 16 28 35 39 40 45 56 59 63 67 76 78 93 105 108
109 114 130 137 143 146 152 155 164 172 193 198 203 212
241 243 244 253
```

The 512 affine forms on the eight-cube give this exact weight distribution: weights 0 and 37 have one word each; weights 14 and 23 have 42 each; 15 and 22 have 54 each; 16 and 21 have 63 each; and 17 through 20 have 48 each. In particular no nonzero affine form vanishes on all the points, so the evaluation code has dimension nine. All columns are distinct, and the constant-one form belongs to the code. This verifies attainment. The [ordinary linear-code table](https://www.codetables.de/BKLC/BKLC.php?k=9&n=37&q=2) gives minimum distance fifteen without requiring the all-ones word; that does not contradict this result. No publication priority claim is made.
