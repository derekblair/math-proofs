# High mass in fiber four forces a useful parity

This complements [the period-free two-fiber exchange](ORDER-EIGHT-SLICE-EXCHANGE.md).
It is a written case proof with exact coefficient checks, not a Lean result
or a resolution of the full exponent-eight case.

Use the same setting, the [7/50 spectral input](https://arxiv.org/abs/2610.14503),
and the two inequalities 2d+a≤1 and 2d+c≤1. Under failure of the
initial consecutive half, the scalar argument in the preceding note
gives a,c>2193/10000, 1931/5000<d<39035/100000,
b<415/100000, and A−64/25<2/1000.

**Claim:** if e>25/64 there is a sparse half.

## Kneser with rounded coset counts

Apply [Kneser](https://arxiv.org/abs/1303.3539) to S₄+S₄,
which avoids S₀. Write i for its stabilizer index in K.
It is a power of two. If S₄ meets m occupied stabilizer cosets,
then m≥ceil(ie) and i a ≤ i+1−2m.
At i=8,16,32, the lower bounds m≥4,7,13 yield a≤1/8,3/16,7/32,
respectively, contradicting a>2193/10000>7/32.
For i≥64, ie>25i/64 and 25i/64 is integral, yielding
a≤7/32−1/i, again impossible. Index one is excluded by a>0.

If i=4, the S₄ support has exactly two secondary coordinates,
because e>1/4 and three occupied cosets would force at least five
sumset cosets. Their difference must have order four, since an
order-two difference makes the two-coset sumset periodic modulo
a larger subgroup. This would make K/H=C₄. However the two occupied
coordinates of S₄ form a negation-invariant pair in C₄. Its
difference must be even, a contradiction. Here the two coordinates
are in the split quotient C₈×(K/H); inversion of (4,u) is (4,−u).
The case i=2 is therefore forced.

## Two ways to use the parity

In C₈×C₂, S₄ has a single secondary parity u, since if it met
both cosets the full Kneser bound would exceed one fiber.
Its square fills the secondary-coordinate-0 part of fiber 0
because e>1/4. Thus S₀ has secondary coordinate 1.

If S₄ has secondary coordinate 0, use the consecutive half of
the new projection j+4u. Twist u by j mod 2, if needed, to
make the mass d₁ of S₃ on u=1 at most d/2; this does not change
S₄ or S₀. The difference of the new numerator and the old
one (both over 128) is −4a−4b₁+4d₁≤−4a+2d<−0.096.
This is more than enough to erase the possible 0.002 excess.

If S₄ has secondary coordinate 1, the largest secondary slice
of S₂ has mass ≥c/2. Since e+c/2>25/64+2193/20000>1/2,
its sum with S₄ fills a coset of fiber 6. The corresponding
opposite secondary slice of S₆, hence of S₂, is absent.
So S₂ has just one secondary coordinate.

* If S₂ is on u=1, use the half given by the sign (−1)^u,
  twisting u by j mod 2 to cut at least half of S₃. Only
  odd first-coordinate fibers may contribute to the half,
  with numerator at most 8b+4d<64/25.
* If S₂ is on u=0, use the sign (−1)^(u+floor(j/2)).
  It flips on every used even first-coordinate generator.
  It agrees with its translate on precisely half the vertices
  for every odd first-coordinate generator. Its numerator is
  exactly 4(b+d)<64/25.

All the displayed signs have equal halves. The exact replay
checks their overlaps and the arithmetic margins. Run
`node check-order-eight-fourth-fiber.mjs`.

Together with the preceding exchange, this limits the no-pair-period
region 2d+a,2d+c≤1 to the narrow middle window 353/1000 < e ≤ 25/64.
Other residual profiles outside that region are not addressed here.
