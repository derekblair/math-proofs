# Difference periods rescue the order-eight rounding

This is a written continuation of [the sumset-period argument](ORDER-EIGHT-INDEX-FOUR.md).
It uses the [7/50 spectral bound](https://arxiv.org/abs/2610.14503) and does
not settle exponent eight in full. No Lean or independent verification.

Use a,b,c,d,e as in that argument, with the original order-eight character
globally least. After both initial half constructions fail, we have
3/8<d≤1/2, d−b>g=4(1+√2)/25, and hence b<29/250. The last rational
bound follows from √2>7/5.

**Claim.** It is also enough that a>1/8 and 2d+a>17/16, regardless of
c. More generally, the proof below only needs a>0 and index two or
four for the stabilizer H of the difference set S₃−S₃ in K.
Indeed the displayed density hypotheses force that index by
[Kneser](https://arxiv.org/abs/1303.3539): the difference set avoids
S₀, the basic bound gives |H|>|K|/16, and index eight would force
at least four H-cosets occupied by S₃ and at least seven occupied
by S₃−S₃. This is incompatible with a>1/8. Index one would
contradict a>0.

## Index two

In the split quotient C₈×C₂, put S₃ in second coordinate 0, and
then so is its reflection S₅. Since d>3/8, all differences and
sums from these slices fill their H-cosets, forcing S₀,S₂,S₆
into second coordinate 1. Let b₀,b₁ and e₀,e₁ be the masses
of S₁ and S₄ in their two secondary coordinates, respectively.
Total parity cuts every generator except the parts b₁ and e₀
(and the reflected b₁). If this half fails, e₀+2b₁>16/25.
As a>0, a translate by a generator in S₀ yields e≤1/2.
Therefore e₁<2b₁−7/50 and b₁>0. This last fact forces c+d≤1/2:
otherwise S₃+S₆ fills the secondary-coordinate-1 part of fiber 1.

Instead take the consecutive half under j+4u mod 8. Its numerator
over 128 is 6b₀+2b₁+4c+2d+4e₁. Using e₁<2b₁−7/50, it is
less than 10b+4c+2d−14/25. Now c+d≤1/2 and b<d−g imply
the numerator is less than 36/25+8d−10g≤136/25−10g<64/25.
So this half works whenever total parity did not.

## Index four

By the full Kneser bound the support of S₃ occupies exactly two
H-cosets. Their difference must have order four: an order-two
difference would make the two-coset difference set periodic by
a strictly larger subgroup. In C₈×C₄ normalize the two secondary
coordinates in S₃ to 0 and 1. Each S₃ slice occupies more than
half its H-coset since d>3/8. The difference and double sums
therefore fill their expected H-cosets. In particular S₀ uses
only secondary coordinate 2, S₂ only 1, and S₆ only 3.

Write b_i for S₁'s mass in secondary coordinate i, d₀,d₁ for
the two S₃ masses, and e₀,e₁,e₂,e₁ for the four S₄ masses
(the repeats follow from inversion). Masses are fractions of the
original K-fiber, so each is at most 1/4. A translate by any
generator of S₀ gives e₀+e₂≤1/4 and 2e₁≤1/4.

Comparing the original least character j with the second
character j+2u gives the necessary inequality

    e₁+e₂ ≥ a+c+√2(b₁+b₂).

This follows by subtracting real cosine eigenvalues on each
of the indicated slices, not from a claim that the second
character is also least.

If b₀=b₃=0, leastness and the two mass caps give
a+c+√2 b≤3/8. But failure of the initial consecutive half
gives a+c+(3/2)b>39/100. The difference is impossible:
(3/2−√2)b<(1/10)(29/250)<3/200.

Otherwise some b₀ or b₃ is positive. S₃+S₆ avoids that slice,
so either d₁+c≤1/4 (if b₀>0) or d₀+c≤1/4 (if b₃>0).
Because each d_i≤1/4, this gives c+d≤1/2.

Consider these two explicit halves of C₈×C₄, numbered by 4j+u:

    0 1 6 7 8 9 14 15 16 17 22 23 24 25 30 31
    0 3 4 5 9 10 14 15 16 19 20 21 25 26 30 31

Their average normalized edge numerator, over denominator 512,
is 8(b₀+b₃)+24(b₁+b₂)+16c+8d+16(e₀+e₁).
Put p=b₁+b₂. The caps and leastness imply
e₀+e₁≤1/2−a−c−√2 p. Substitute and drop
16(1−√2)p≤0 to get a numerator at most 8b+8d+8−16a.
Since the original consecutive cut failed,
16a>256/25−24b−16c−8d. Thus the average is less than

    32b + 16(c+d) − 56/25 ≤ 32b + 144/25 < 256/25.

At least one of the two halves lies below N²/50. The exact replay
checks the coefficient vectors of both cuts, the cosine difference,
and the strict rational margins. Run `node check-order-eight-difference.mjs`.

## Residual frontier

The sumset argument and this difference-set argument together reduce
remaining profiles with a least order-eight character to those
where neither applicable set has index-two or index-four period;
in particular both elementary density triggers must fail. Index
eight or higher can sometimes be ruled out even when the simple
trigger fails, using the exact Kneser bound
x≤1+ρ−2ρ ceil(d/ρ) at density ρ=|H|/|K| (x=a or c).
Other profiles can have 2d+x≤1, so establishing the result in all
exponent eight will require a new input in addition to those tests.
