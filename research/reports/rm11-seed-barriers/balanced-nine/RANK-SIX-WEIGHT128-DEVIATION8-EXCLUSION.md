# Deviation eight: two flips need 28 lows

This report supersedes the earlier deviation-eight closure claim.
An audit found a factor-of-two error in its projection magnitudes:
the four-point transform must be evaluated on the literal values
{-14,-6,2,10} and divided by four. The replay below does that and
includes exact magnitude controls for unchanged sectors.

The [root census](RANK-SIX-WEIGHT128-DEVIATION8-ROOTS.md)
and the separate deletion-only continuations are unaffected.
The corrected replay here excludes **only** two flips with 24
lows, in affine ranks three and four. The one-flip case and the
two-flip case with 28 lows remain open. This is not Lean-verified.

## Exact quadratic root bank

On the active six-space choose the split quadratic form
q(x)=x₁x₂+x₃x₄+x₅x₆, with nondegenerate polar form B.
In polar coordinates the root shift is

    η(b) = (-1)^q(b) ∑_{x∈S} h_x (-1)^(q(x)+B(b,x)),

where h_x=1 for a deletion and h_x=2 for a flip. Then
Y's sector mean is -8+η(b). The code uses ordinary dot
coordinates, i.e. the invertible swap of partners in each
polar pair. Modulo three Ω is the support of η, and each
direction in Ω needs a low.

Translating S by c translates b by c and preserves η.
For a symplectic map L, write q(Lx)=q(x)+B(v,x).
Summing (-1)^q over the whole space and translating the
sum by v gives q(v)=0, since the sum is nonzero.
Thus replacing S by LS and b by L(b+v) also preserves η.
These affine changes of frequency preserve the spectral
feasibility of each ternary row; they only reindex its
Walsh magnitudes (spatial linear change and modulation).

One can therefore take 0∈S and put its span in a
canonical position for each polar rank. To see that no
span is omitted, choose a symplectic basis of its
nondegenerate part, then complete its radical basis to
hyperbolic pairs in the ambient space. In dimensions
three and four this gives polar ranks 0/2 and 2/4,
respectively. The code enumerates all subsets spanning
each canonical subspace, all choices of the flipped
sites, and keeps precisely the mean-cap and low-budget
candidates. It generates 6,384 roots for one flip in
rank four, 135 for two flips in rank three, and 2,520 for
two flips in rank four. The Ω sizes are respectively
28, 24 and 24.

## Exact slice incompatibility at the low budget

At two flips the ternary root support Ω has 24 directions.
If m=24, each of those sectors has exactly one low and every
outside sector has none. In each non-origin V row the ternary
spectrum is therefore supported in Ω.

Enumerate the local per-row magnitude menus by computing the
ordinary four-point Walsh transform on all 256 ordered
quadruples in {-14,-6,2,10}. Divide its nonconstant
coefficients by four. Among the no-low menus the means -14,
-8 and -2 give magnitudes {0}, {6}, and {0,12}. The root banks
retain the exact mean in each frequency position.

A root of affine rank r has Ω constant on the fibers of the
frequency projection onto r coordinates. Split an arbitrary
required V row into 2^(6-r) spatial slices of size 2^r.
By partial inverse modulo three, every slice's ternary
spectrum is supported on those quotient points. Enumerate
all 0/±1 assignments on them, recover the centered ternary
tables, and compute their ordinary integer slice spectra.
Any scaling sign from the modular inverse is already covered
by enumerating both signs.

For each full-spectrum fiber, enumerate every sign and
allowed magnitude from the exact local menus. Invert the
four- or eight-entry fiber and retain only integral inverse
magnitudes. A necessary (relaxed) condition is that the same
four or eight slices give the required sorted magnitude
tuple in every column. The pair-compatibility filter keeps
every tuple satisfying the full column test.

In rank three, 135 root assignments give 69 distinct
per-column profiles and 69,795 candidate eight-slice
tuples, with zero matches. In rank four, 2,520 assignments
give 412,416 candidate four-slice tuples, also with zero
matches. Therefore two flips at this deviation require
m=28.

Replay: `python3 rank-six-t8-flips.py` with C++20.
