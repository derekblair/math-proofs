# A valid completion screen for the two rank-two templates

This is a necessary-condition screen for the anisotropic rank-two
profile of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/abs/2610.17897).
It rules out 57,384 of the 65,796 candidate zero planes in the
two [signed-defect templates](RANK-TWO-SIXTEEN-DEFECT-ORBITS.md).
Neither template is completely excluded. The screen is exact
integer computation, not a Lean proof or an independent review.

## Exact formulation of the target

Translate a candidate zero plane P of the normalized template h
to a linear two-plane D, so h vanishes on D. Character multiplication
and the translation preserve the condition Hh = 4 mod 8.
Let Q be zero on the annihilator of D and one elsewhere, and choose
the four-entry bent table e on D such that He = -2(-1)^Q (zero off D
in the spatial domain). Then v=h+e has values 0 or ±1 and
|Hv| <= 14, Hv = 2(-1)^Q mod 8. These are independent of u.

Thus a completion here is precisely a choice of signs for u on the
remaining 116 zero positions of h outside D such that Hu(0)=0,
Hu is 0 or ±8 on the sector Q=0, and Hu is ±4 or ±12 on Q=1.
This would yield a balanced nine-bit table from signs u+v and u-v;
the Walsh cap is 28 and the known unrestricted upper bound on
nonlinearity implies equality. The sector originally containing
frequency zero can move under affine normalization. Modulating u
moves this sector back to the annihilator without altering its
spatial support, which suffices for this necessary-condition screen.
There is no combined bound on |Hu|+|Hv|.

## Screen

Index the four frequency sectors by the characters of D. In
the three active sectors let k_a count the magnitude-four
coefficients of Hu. The preceding identities give
h0 + 2 sum(k_a) = 32, h0 >= 8, so their sum is at most 12.
The projected four-point Walsh sums on a spatial fiber have
the same parity in every sector. Their squared sums therefore
agree modulo four after summing over all 64 fibers. By Parseval
the active squared sums are 144 - 2 k_a, so the three k_a
have the same parity. Projecting u over the empty fiber P yields
zero, so a single low coefficient in any active sector is
impossible: modulo three it would be a nonzero signed character.

For each active projection, its ternary spectrum comprises
exactly the k_a signed nonzero coefficients. The inverse at the
empty fiber is zero, so the sum of their signs is divisible
by three. Frequency translations and a global sign preserve
the inverse support. The checker enumerates all inverse masks
for k_a in {0,2,3,4}, taking one frequency to zero and considering
the possible sign arrangements. The distinct mask counts are
1, 63, 651, and 31,248. These masks must vanish on every empty
fiber and be nonzero on every singleton.

If some k_a is zero, the screen conservatively does not reject
the plane unless the single-mask conditions already exclude
zero. Otherwise every parity-compatible triple with sum at most
12 has at least two counts at most four. For a fiber containing
two nonzero entries of u, there are one or two nonzero active
ternary projections. For three nonzero entries, at least two
active projections are nonzero. For four, the active count is
0, 1, or 3. This follows by applying the four-point Walsh matrix
to each possible local sign pattern. The checker constrains
each fully available triple; if just two masks are available,
it only requires that they do not both vanish on a three-entry
fiber. This is an over-approximation, never an existence test.

| Template | Zero planes | Excluded | Still possible |
|---|---:|---:|---:|
| 0 | 32,946 | 27,624 | 5,322 |
| 1 | 32,850 | 29,760 | 3,090 |

Run `python3 radical-rank-two-support-screen.py` in this folder.
It enumerates every zero plane directly without assuming
a stabilizer classification. The survivors need a signed ternary
and integer spectral feasibility check.
