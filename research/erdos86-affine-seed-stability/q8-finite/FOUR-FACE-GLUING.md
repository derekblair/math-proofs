# Joining the four-face and Fourier tests at 683 edges

This is a diagnostic for a finite relaxation, not a graph, new extremal bound,
or Lean proof. The unrestricted question remains 682 versus 683.

## Four-face compatibility refutes the earlier integer pseudo-profile

Take the six three-face types in INTEGER-MOMENT.json, ordered by their
zero-based feature indices (41,73,74,87,88,91). If these were the only types
occurring in a graph, each of its four-faces would have one of the following
facet-count vectors:

    (0,0,0,0,0,8)
    (0,0,0,2,4,2)
    (0,0,1,0,4,3)
    (3,2,0,0,2,1)
    (4,4,0,0,0,0)

The portable check derives the 128 allowed labelled three-face graphs from
literal square masks. Split a four-face into two of them, A and B. A connector
set is valid iff it is independent in A intersect B: if a pair of joined
vertices is adjacent in both layers, precisely the square that crosses the
split would be complete. Conversely every possible forbidden square is in one
layer or crosses by such a pair. Check the six remaining facets of every
allowed completion. The check finds 536 compatible labelled four-faces, and
exactly the five vectors above.

Their dot products with (2,-2,-2,-2,1,0) are nonnegative. Every three-face
of Q8 is a facet of exactly five four-faces. Hence any Q8 graph with
this support has nonnegative dot product for its global three-face counts.
The earlier integer pseudo-profile instead gives -1904. This explicitly
shows the old profile is not gluable, without using a numerical solver in
the verification.

## An exact rational pseudo-profile still passes these stronger rows

FOUR-FACE-RATIONAL.json gives a nonnegative weighted distribution on eight
literal square-free Q4 masks, of total mass 1,120, together with an exact
pair-moment profile. Every local three-face is counted by projecting the
literal mask to all eight of its facets and dividing the aggregate by five.
The resulting mass is 1,792. All Q3-visible marginal equations in MOMENTS.md
hold. The additional pair categories visible in Q4, parallel at fixed
distance three and distinct-axis at common fixed distance two, occur in
exactly one Q4 per pair and have the listed exact counts.

The distribution also has the full local vertex-degree histogram implied
by 170 degree-five and 86 degree-six global vertices: its degree-j mass is
170 binom(5,j)binom(3,4-j) + 86 binom(6,j)binom(2,4-j). Its empty, opposite,
and all even square masses are 90, 75, and 345, respectively, giving six
empty, five opposite, and 23 even squares (each square belongs to 15 Q4).
Exact three-face square incidences give the same totals. All first edge-pair
Fourier PSD rows hold in rational arithmetic.

Run `python four_face_glue_check.py` with the two JSON files in this directory.
The second certificate is rational, not a certificate of integer feasibility.
It does not simultaneously enforce the additional ambient-edge/SOS rows of
[Zhou et al., Appendix B.2](https://arxiv.org/html/2611.27284v2#A2.SS2), or any
global arrangement of the local masks. This tells us exactly which simpler
four-face/edge-Fourier relaxation is still insufficient.
