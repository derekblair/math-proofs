# Weight 128 at deviation four requires twenty-four lows

At rank-six weight 128, the [deviation-four reduction](RANK-SIX-WEIGHT128-HYPERPLANE.md)
leaves four deletions. An exact moment check forces m=24
and an affine sign character on the four deleted positions
for the half-sum root. This subcase and the higher
deviations remain open. This is not a Lean verification.

A four-term signed root perturbation has ternary Walsh
support 16, 40 or 64. Since m<=32, the deletions form an
affine plane with affine epsilon signs; the changed means
are +4 or -4 relative to baseline -8 on an affine four-flat
G and zero off G. The two signs occur 12 and 4 times
respectively because the sum of mean shifts is 8t=32.
There must be at least 16 lows on G. Each non-origin V
row has at least two ternary support points outside G:
otherwise its entire integer Walsh support is contained
in an affine span with at most 16 points outside G, but
at least 40 of the 48 outside directions are unchanged
mean -8 with projected magnitude six. Here the outside
cost is at most 16 and a changed outside sector costs
at least two. Every mean--8 sector contributes exactly
as many outside-row ternary occurrences as its low
count. Therefore at least six lows lie outside G.
Together with the even distance condition, this leaves
m=24, 28 or 32.

The four occupied half-sum root positions have either a
bent sign table (root magnitudes two everywhere), or
an affine sign table (root magnitude four on a single
annihilator coset S, zero elsewhere). S either equals
G or is disjoint. For each of these three placements
and each m, the checker enumerates the local four-point
U and V spectra. In U, the two active entries belong
to {±4,±12} and two singular entries to {0,±8}.
Swapping which pair is active just shifts the radical
frequency, so the inverse magnitude possibilities are
unchanged. In V the normalized entries belong to
{-14,-6,2,10}; cancel the radical linear sign by the
distinguished-row shift as before. The two sectors are
enumerated independently, a relaxation valid for exclusion.

For each type of root pair, a local row records h0+2h2,
h0, the V low count, the sum of U and V squared projection
magnitudes in each non-origin row (divided by four), the
outside-G low count, and the type indicator. By
complementarity of spatial u and v, each of the three
combined energy totals is 1024 in these units.
The overall U moment is 72-2m; h0>=2 and the outside-G
low budget is at least six. Seven fixed integer
separators exclude all three m values for bent U signs
and the m=28 and m=32 cases for both affine placements.
The two m=24 affine placements are not excluded.

Replay `python3 rank-six-128-t4-moments.py` with NumPy.
The verifier uses exact integer arithmetic and no optimizer.
