> **Audit correction.** The one- and two-flip exclusions below are withdrawn. The executable used the wrong scale for the four-entry radical transform. The deviation-eight case remains open; the separate deletion-only and three-/four-flip exclusions are unaffected.

# Rank-six weight 128: deviation eight is impossible

The [root census](RANK-SIX-WEIGHT128-DEVIATION8-ROOTS.md)
and its continuations ruled out zero, three and four flips
at deviation eight. This note excludes the one- and two-flip
profiles and closes deviation eight. It is a written
reduction and integer replay, not end-to-end Lean
verification. The rank-six weight-128 residue requires
an even deviation from 10 through 20; other residues of
the balanced nine-variable nonlinearity 242 question are
not settled by this result.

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

## A row with at most one exterior ternary term

Each non-origin V row is an ordinary ternary table on the
six-dimensional active spatial space. A sector with mean
y is four values from {-14,-6,2,10}; its non-origin
projections are the nonconstant four-point Walsh
coefficients divided by four. Enumerating all 256 local
quadruples gives the necessary per-row magnitude options.

If m=|Ω|, there is exactly one low at each Ω direction,
none outside, and all non-origin V row spectra are zero
modulo three outside Ω. This covers one flip and the
two-flip minimum. In the two-flip m=28 case there are
four surplus lows. For any exterior sector (mean -14,
-8 or -2), the number of projected coefficients
nonzero modulo three across the three non-origin rows
is at most its number of lows. Hence some row has at
most one exterior nonzero ternary coefficient. The
replay checks the clean case and every possible position
of that outlier. At Ω it allows the union of all local
magnitude options, which enlarges rather than restricts
the possibilities. The outside options retain only
multiples of three except at the specified outlier.

## Exact slice incompatibility

A root of affine rank r has Ω constant on the fibers of
the frequency projection onto r coordinates. In a
candidate row the ternary spectrum is consequently
supported on these fibers, with at most one extra fiber
needed for an outlier. Split the spatial row into
2^(6-r) slices of size 2^r. After partial inverse Walsh
over the frequency fibers, each slice's ternary spectrum
is supported on the indicated quotient points. Enumerate
all 0/±1 assignments on them and compute the centered
inverse modulo three, then the ordinary integer Walsh
spectrum of each slice. This is complete because the
centered residues uniquely recover a ternary table.

Independently, for each quotient column, enumerate the
allowed full-row magnitudes from its actual means and
every sign. Invert the four- or eight-entry fiber;
only integral inverse values can come from the spatial
slices. Matching the resulting sorted magnitude tuples
is necessary and deliberately relaxes the order and signs
of the slice values. Pair compatibility speeds up the
join without removing any compatible tuple.

The rank-three two-flip minimum and surplus both have
zero compatible eight-slice joins. The rank-four two-flip
minimum and surplus both have zero compatible four-slice
joins. The one-flip bank allows 504 relaxed joins, but
none lifts to the original ordered signed problem with
even row weight. The lift tries each signed representative
of each magnitude vector and each possible slice ordering.
It recomputes the full Walsh transform and checks the
per-direction magnitude menus and Parseval's even-weight
condition. Thus no root considered admits even one row
of the required kind.

Replay with Python 3 and C++20:
`python3 rank-six-t8-flips.py`. The five named C++ inputs
must be in the same directory.

