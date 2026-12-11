# Quartic exterior normal forms at polar ranks four and six

Consider the rank-eight, 33-site, minimum-cut-twelve branch of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4)
with a seven-dimensional minimum-direction span. Restricted
[polar rank two is excluded](RANK-EIGHT-D158-RANK-SEVEN-RESTRICTED-POLAR-RANK-TWO-EXCLUSION.md).
This note gives a smaller search space for ranks four and six.
It does not exclude either rank.

Use normalized Fourier coefficients on the seven-dimensional
exterior direction cube. Let $\sigma=(-1)^{q_e}$ where $q_e$ is
the exterior affine quadratic, and put
$h=(W_{\rm ext}+1+2\sigma)/4=(-1)^f$.
For the signed singleton vector $X$ one has
$4\widehat h=X+\delta_0+2\widehat\sigma$.

## Rank four: one affine flat plus a cubic

Here $8\widehat h$ is integral and odd exactly on an affine
four-plane $C$ parallel to the polar image $P$. For an affine
four-cube $a+T$, the parity of the number of minus signs of $h$
is eight times its mean modulo two. Fourier inversion therefore
identifies this parity with $|C\cap T^\perp|\bmod2$, which is one
exactly when $P\cap T^\perp=0$. If the directions are complementary
there is one intersection; otherwise every nonempty intersection
has even size.

On an affine five-cube the relevant factor is sixteen times the
mean, so the same granularity proves that every fifth difference
of $f$ vanishes. Thus $f$ has degree at most four. Its fourth
derivatives are those of the indicator of any affine codimension
four flat whose defining coefficient vectors span $P$; in the
transverse case the four equations have one solution, and in all
other cases the count is even. Therefore **$f$ is the indicator of
an affine three-flat plus a cubic**.

Allow a general affine change and add an affine function to the
cubic component, then use the [179 public cubic representatives](https://langevin.univ-tln.fr/project/agl7/data/B-2-3-7.dat).
The affine three-flat remains in that family, and adding the
affine function just shifts and globally signs the Fourier array.

For a fixed cubic sign and a proposed three-flat, flipping signs
on that flat shifts the unnormalized Walsh array by twice the
eight-point local Walsh transform, with the affine translation
character. To obtain divisibility by sixteen, the restricted cubic
on that flat must have even weight. If affine, its local Walsh
values are zero or magnitude eight, so the original cubic Walsh
array must already be divisible by sixteen. If the local quadratic
has rank two, the magnitudes are zero or four; the original
residue-eight set must then be an affine hyperplane, with normal
in the three-flat's directions.

The [exact intake](w136-rank7-r4-flat-intake-1111-terminal.log)
finds 52 cubic representatives of the first residue type and
109 of the second, discarding the 18 others. It tests 10,962,096
flat placements after the direction-inclusion filter. Of them
1,253,792 pass the local Walsh type and 247,251 pass the integral
amplitude and odd-coset tests, before normalizing the exterior
origin, choosing the phase, or imposing the occupancy conditions.
These are search rows, not inequivalent configurations.

The [source archive](w136-rank7-r4-flat-intake-1111.tar.gz.b64)
contains the table reader and finite search. After decoding and
extracting, pipe the reader's output for the public cubic data into
the compiled C++20 intake.

## Rank six: the Pfaffian quartic derivative

Now $16\widehat h=4X+4\delta_0+8\widehat\sigma$, whose parity
support is an affine six-plane. The number of minus signs on any
affine five-cube is even: its parity is the size modulo two of
the intersection with the cube's two-dimensional annihilator, and
a nonempty intersection has dimension at least one. Hence $f$
again has degree at most four.

On an affine four-cube the corresponding parity equals four
times the mean of $\sigma$ modulo two. The terms from $X$ and
$\delta_0$ give even contributions. The mean of a four-variable
quadratic sign is zero or has magnitude $1$, $1/2$, or $1/4$,
according to its restricted polar rank and radical. Four times
that mean is odd exactly at rank four, where no radical remains.
The fourth derivative is therefore the Pfaffian of the
alternating polar form on the four directions.

In coordinates with the polar pairs $(1,2),(3,4),(5,6)$, the
quartic part is represented, modulo cubic terms, by
$x_1x_2x_3x_4+x_1x_2x_5x_6+x_3x_4x_5x_6$.
The fourth derivative of this expression is the same Pfaffian
by bilinearity, checked on the coordinate quadruples. This
restricts the rank-six quartic part to a single linear orbit,
before the lower-degree constraints are used.
