# An index-four repair when parity alone is insufficient

This extends the [order-eight quotient argument](ORDER-EIGHT-QUOTIENT.md).
The result is a written case reduction, not a proof of general exponent
eight or unrestricted Erdős #128. No Lean or independent review yet.

Use the same fiber notation a,b,c,d,e. Assume that the character is
of order eight and attains the least normalized eigenvalue, and use
the [7/50 spectral input](https://arxiv.org/abs/2610.14503).
If the two initial half constructions fail, then d≤1/2 and
d−b>g=4(1+√2)/25; in particular d>3/8 and b<1/2−g.
In this residual region the following conditions suffice:

    c > 1/8  and  2d+c > 17/16.

Apply [Kneser](https://arxiv.org/abs/1303.3539) to S₃+S₃, which
avoids S₆. Its stabilizer H inside the kernel K has
|H|≥(2d+c−1)|K|>|K|/16. Index one is excluded by c>0.
If the index is eight, S₃ occupies at least four H-cosets since
d>3/8. The full Kneser bound then forces S₃+S₃ to occupy at least
seven H-cosets of fiber 6, inconsistent with c>1/8.
The remaining indices are two and four.

## Index two

S₃ is in a single H-coset, since otherwise the full Kneser bound
exceeds a fiber. In C₈×C₂ (the projection splits since a lift of
1 has order eight), twist the second coordinate so S₃ and S₅
have second coordinate 0. Their double and difference sums fill
the coordinate-0 cosets of fibers 6 and 0, so S₂,S₆,S₀ have
second coordinate 1. The mixed sum S₃+S₆ fills the coordinate-1
coset of fiber 1 since d+c>1/2, so S₁,S₇ have second coordinate 0.
Total parity therefore cuts every generator except possibly S₄.
If a or b is positive, e≤1−d: for a>0 an internal translate
in fiber 4 gives 2e≤1, and for b>0 translate between fibers 3 and 4.
The edges in either parity half are at most eN²/32<N²/50
since d>g>9/25. If a=b=0, failure of the initial consecutive
half implies c>39/100; now S₂+S₂ fills the second-coordinate-0
part of fiber 4, so there are no exceptions to total parity.

## Index four

By the full Kneser inequality S₃ occupies exactly two H-cosets:
it cannot fit in one, while three would force at least five, more
than a fiber. Their difference has order four in K/H. Otherwise
the sum of the two-coset support with itself consists of two
cosets and has a larger stabilizer, contradicting the definition
of H. Hence K/H=C₄ and G/H=C₈×C₄. After twisting the second
coordinate by a multiple of the first and choosing its sign,
the two occupied second coordinates in fiber 3 are {0,1}.
Each coordinate slice contains more than |K|/8 points, as
the other has at most |K|/4 and d>3/8. Each of the sums or
differences of such slices fills its H-coset.

Consequently S₆ lies entirely in coordinate 3, the unique
complement of {0,1,2} in the support of S₃+S₃. By symmetry S₂
lies in coordinate 1. From S₃−S₃, S₀ lies in coordinate 2.
Since c>1/8, S₂+S₂ fills coordinate 2 of fiber 4, so S₄
avoids it. Since c>1/8 and both slices of S₃ are larger than
|K|/8, the sum S₃+S₆ fills coordinates 3 and 0 of fiber 1.
Thus S₁ uses only coordinates 1 and 2, and S₇ is its reflection.

Now use the new projection (j,u)↦j+2u mod 8, not the original
projection j. Its consecutive half has no contribution from
fibers 0, ±2 (they all map to 4). Both ±1 and ±3 map into
lags ±3. Fiber 4 has no zero lag and contributes at most 2e.
The edge numerator is therefore at most 2(b+d+e).
If a or b is positive, e≤1−d as above, giving ≤2(1+b)
<3−2g<64/25. If a=b=0, failure of the original consecutive
half forces c>39/100, incompatible with S₂ in one H-coset.
Thus every branch has a sparse half.

## What remains

Failure of the initial consecutive cut forces
c>16/25−a−d/2−3b/2, hence 2d+c>16/25−a+3g/2.
For a≤3g/2−97/200 (about 0.0944 of fiber 0),
this yields both c>1/8 and 2d+c>9/8, using d≤1/2.
The argument therefore closes the full a=0 slice including
nonempty fibers ±1, and a continuous neighborhood of that slice.
For a larger than this threshold, profiles can avoid the stated
trigger. In particular it would be unsound to extrapolate to
all exponent eight based on a grid screen.

The included exact replay counts 124 scalar residuals at
denominator 32 in the a=0 slice, 12 not covered by the previous
index-two-trigger test. It also constructs an actual graph on
C₈×C₄×F₂³ with index-four period and minimum 1,312 edges among
all 70 original whole-fiber halves, above N²/50. The new projection
gives a half with 608 edges. This fixture demonstrates the rounding
mechanism; no global-least-spectrum claim is needed for it.
Run `node check-order-eight-index-four.mjs`.
