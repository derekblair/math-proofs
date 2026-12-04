# A finite rooted-edge certificate: at least 35 even squares in the near-regular case

A square-free 683-edge subgraph of the eight-cube whose vertex degrees are all
five or six has **at least 35 even coordinate squares**. This is a
computer-assisted conditional bound. It does not settle either the
remaining degree profiles or the unrestricted 682-versus-683 question.
There is no Lean claim.

A coordinate square is even if it contains zero or two retained edges.
Let z count empty squares and o count squares with exactly two opposite
retained edges. The earlier empty-square result (../EMPTY6.md) gives z≥6.
There are 170 degree-five and 86 degree-six vertices, so the 3-star count
is 3420 and the adjacent edge-pair count is 2990. A square with 0,1,2,3
edges contributes respectively 0,0,either 0 or 1,2 adjacent pairs.
Consequently 2990=7·683−1792+z−o, giving o=z−1.
The number of even squares is odd: each edge is in seven squares, and
the total number (1792) is even. Our previous bound gives at least 23
even squares (../DEFECTS-23.md); we exclude all six odd cases from 23 through 33.

## Root consistency

For an ambient edge uv in direction i record its retention bit r. Each
of the other seven directions gives three bits: the parallel connectors
at u and v, and whether the translated edge parallel to uv is retained.
The seven multiset entries, up to simultaneous reversal of u and v, give a
root profile. A retained root has no state 7. A missing root has a state 7:
otherwise adding it would preserve square-freeness, contradicting the
published 683 upper bound for Q8. Both endpoint degree sums are five or six.
These conditions leave 208 allowable root profiles. This is the edge-root
sampling device from [Zhou et al., Appendix B.2](https://arxiv.org/html/2611.27284v2);
this proof does not reproduce or require their other rows for 684.

For each labelled four-face, root in turn at any of its 32 ambient edges
and list the induced three external direction states. Equivalently choose
one ambient edge of Q8 and three of its seven other directions. Thus the
sum of the four-face count-vectors equals the sum of the global root
count-vectors (each full root expands to 35 three-subsets). These
identities are exact; no model of independent faces is assumed.

We include the original fifteen pair-moment variables and Fourier PSD rows
of ../MOMENTS.md, the three-face feature counts, the exact induced
four-face degree histogram, and the remaining two pair types visible
in Q4. The three-face/four-face count relation and the two additional pair
types are explained in ../FOUR-FACE-GLUING.md. An induced four-face has
no isolated vertex: each ambient degree is at least five and only four
directions are discarded. There are 1120 four-faces and each square is
in exactly 15. With u=(E−23)/2 where E counts even squares, the sum of
the four-face even counts is 345+30u.

## Exact separating combination

All multipliers in ROOT-DUAL.json are integers in a fixed scale 10^6.
certify.py reconstructs the rows as rational numbers; for a lower-bounded
row the effective multiplier is nonnegative, and for an upper-bounded
row it is nonpositive. Thus the combination evaluates to at least its
combined right-hand side. Upper-bound this same linear expression by
choosing, for each pair-count and three-face-type variable, the extremal
allowed endpoint of its interval; summing the largest permissible
ambient-root price over the 1024 ambient edges; and using z≥6 and
o=z−1 in the two defect coefficients. The sum of the two coefficients
is nonpositive, so z=6, o=5 maximizes that part even though z need not be
six. The remaining lower target for the sum of four-face scores, plus
7,587,420 times u, is 44,519,552.

Every square-free Q4 restriction without an isolated vertex has nonpositive score. The literal C++
replay proves this by exhaustive search: split into two square-free
three-cube layers A and B, simultaneously reduce the ordered pair under
the 48 cube isometries, and enumerate arbitrary connecting subsets
independent in A intersect B. This is necessary and sufficient to
avoid crossing squares. The orbit reduction is only for the two layers:
every compatible connecting subset of each ordered representative is
tried. All score features and the isolate test are invariant under
simultaneous relabelling. There are 179,136 ordered layer pair orbits,
26,135,353 marked completions and 7,596,850 no-isolate marked completions.
The actual score evaluation and comparison are integer arithmetic.
Dual discovery used a numerical linear solver, which is not needed for
replay and does not form any part of the proof.

For u between zero and five inclusive, the total of the four-face term
and the positive auxiliary term is at most 7,587,420u. Subtracting
this from 44,519,552 leaves exact margins from 44,519,552 at u=0
down to 6,582,452 at u=5, all strictly positive.
This is the contradiction. Run bash replay.sh; default software is
Python 3.10+ and a C++17 compiler. The verifier has a portable extraction
fallback and uses BMI2 on detected Linux hardware only for speed.
