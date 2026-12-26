# The four-flip branch at rank-eight half-distance 170 is impossible

At d=170, the four-flip set must be an affine plane by
[the quotient-capacity replay](RANK-EIGHT-D170-FLIP-SHAPES.md).
Here that last shape is eliminated for both quadratic types.
Only the six- and eight-flip branches remain at d=170. Neither
whole rank-eight profile is decided and this is not Lean-verified.

Use [the integer half-row setup](RANK-EIGHT-D170-ZERO-TWO-FLIP-EXCLUSION.md):
on a 7-dimensional affine frequency side the integer spectrum is
Hh=2H_7(a)+3H_7(g_odd), where a is the centered ternary half-row.
A proper affine hull of the ternary spectrum of a would force
H_7(a) to vanish on the complement of that hull. This complement
contains an affine 6-flat and has at least 64 points. If the side
has exactly eight spectral points of full affine rank, H_7(a)
has magnitude 27 on an affine basis of that side: the weight-six
and weight-seven frequencies in the normalized replay.

Put p=H_8(epsilon 1_F), s=sigma p and Hh=sigma(b+3s), where
b belongs to {12,-4,-20,-36}. Since F is an affine plane, the
projection of F along the spatial pairing direction is either
one-to-one or pairs every point with another point of F. In the
latter case g_odd=0. In the former case g_odd consists of four
signed points on the projected affine plane. The Walsh transform
of four signed points on an affine plane has one of two forms:
- zero off one affine codimension-two flat, magnitude four there;
- magnitude two everywhere with a quadratic phase up to an affine
  term, factoring through the two linear forms dual to the plane.
Indeed the sign function in two variables is either affine or
a bent quadratic. These statements apply both to p and to H_7(g_odd)
when the latter is not zero.

## Case 1: p has magnitude four on one flat

There are 64 nonzero values of s, and sum s=16|F|=64, so precisely
24 have s=-4. If H_7(a)=0, the value b+3s must be divisible by three
and of magnitude at most 12. The only options are (b,s)=(12,-4)
and (12,0). The first holds on at most 24 frequencies globally.
The second requires |H_7(g_odd)|=4, which holds on at most 32
frequencies of the side. At most 56 positions are therefore zero
in H_7(a), proving full affine rank.

For a side of size eight, take the affine basis of integer peaks
described above. If H_7(g_odd)=0, these peaks give |Hh|=54,
exceeding the global bound 48. If H_7(g_odd) is of the first
plane type, some peak is outside its proper affine support and
the same contradiction holds. If it is of the second type, all
eight peaks give |Hh|≥54−6=48, so each requires p nonzero.
But the support of p is an affine 6-flat globally and cannot
contain an affine basis of a 7-dimensional side.

## Case 2: p has magnitude two everywhere

If H_7(a)=0, again b+3s is divisible by three and of magnitude
at most 12, now with s in {-2,2}. The sole option is (12,-2).
A proper side hull would therefore make s/2 constant on a
6-flat. This is impossible: multiplying p/2 by sigma gives a
quadratic sign of polar rank at least 8−2=6. For a quadratic
with polar rank at least six on an eight-dimensional space,
every subspace on which its sign is constant has direction
totally isotropic, of dimension at most 8−6/2=5.

Thus each side has affine rank seven, and if a side had size
eight it would again have an affine basis of peaks of magnitude
27 in H_7(a). The global bound is now |Hh|≤42. At every one of
these peaks |H_7(g_odd)| must be four, since otherwise
|Hh|≥54−6=48. Those magnitude-four positions cannot contain
an affine basis, as they lie in a proper affine flat.

In both cases each side therefore contains at least nine spectral
points. At w=4 we have m=21, giving an affine evaluation code of
length 21, dimension nine, and distance at least nine. This
contradicts the Griesmer length lower bound 24, or the repeated
residual argument given in the zero- and two-flip proof.

Run `python3 rank-eight-d170-four-flip-plane.py` for the finite
sign table, peak-basis rank, two scalar screens and code bound.
