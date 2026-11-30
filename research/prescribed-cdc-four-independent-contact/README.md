# Four independent corridor choices force six-mark contact after a full/full fork

For an actual trivalent rooted marked tree use nonzero Klein colors,
root gauge A=(0,1), and exact attainable loads (p,v) with p even and
v odd. The palette tau fixes p and swaps v with p+v. Consider a path
starting after a genuine full/full fork and ending at a common edge
whose opposing branch also uses all six marks. If four distinct
off-path branches between these locations supply linearly independent
attainable high words, one from each branch, then the original tree
quotient has a nowhere-zero Klein flow. The off-path branches need
not all be full; all choices are actual physical branches.

In particular a no-flow quotient cannot have five degree-three common
core sites on a path. No robust six-mark conjecture resolution or
arbitrary-profile statement is claimed.

## An exact rank-one conditioned projection

Fix a nonzero functional ell on the even word space of six marks,
represented by parity on a nonempty proper subset of marks. Up to
relabeling and complement its size r is 1, 2, or 3. Complement agrees
on high words (even total) and flips the low parity bit (odd total);
it does not change the cardinality needed below.

Use the two exact marginal sets

    D = {(p, ell(v))},   E = {(v, ell(p))}.

For a pair (w,b), let S(w,b)=(w,b+ell(w)), a linear involution.
Use XOR sumsets of such extended words. Independence between the two
actual children and their separate tau stability give the exact fork:

    U = E_X + S(E_Y)
    D_parent = U union S(U)
    E_parent = (D_X + S(E_Y)) union (D_Y + S(E_X)).

Indeed the orientation L(X)+R(Y) yields high v_X+v_Y and low
p_X+p_Y+v_Y. For D, its low parity is ell(p_X)+ell(p_Y)+ell(v_Y);
the reflected orientation adds ell(v_X+v_Y). For E, tau identifies
the exact (p_Y+v_Y,ell(p_Y)) set with E_Y. Adding ell(p_Y+v_Y)
to that bit recovers ell(v_Y), so the high parity paired with the
new low word is precisely the sum of the two needed stored bits.
The other orientation exchanges X and Y. No joint-profile relaxation
is used to derive this projection recursion.

Both coordinates are monotone under independent subset inclusion.
A smaller lower row with the same support may therefore replace a
larger row **only for this projection lower-bound argument**. It
does not replace its physical branch, exact joint loads or marked
cuts. Generate projection lower rows from all six leaf states under
mark permutations preserving the chosen split and both-orientation
forks. Complete lower covers have counts listed in the replay.
An independent implementation regenerates every relative image and
verifies that each fork contains a row of the same support. Its
computations use cached 16-bit XOR translations rather than the
generator's mask-shift code. A separate Python checker verifies
the projection formula on 1,984 literal physical child pairs/splits.

Terminal minimum E sizes by split:

| split size | actual full branch | actual full/full fork |
|---|---:|---:|
| 1 | 12 | 55 |
| 2 | 11 | 54 |
| 3 | 12 | 56 |

In particular the two relevant E sizes always sum to at least 65.

## Quotient matching after four persistent-axis choices

At the terminal common edge choose one final palette axis X other
than the fixed stem color A. Work backwards through all forks,
including arbitrary unselected gaps, keeping X available. Selecting
it changes the currently forbidden axis f to the third color of
{X,f}, again not X. This is the prior persistent-axis palette
lemma (ordinary Lean PathFive.lean); no restrictions on gaps.
Fix all other off-arm choices except the four selected tau pairs.
They contribute four independent differences on X, filling a
translate of their four-dimensional binary space H on that axis.

Use Y=A as the other final axis. The quotient by X·H has 64 states:
the full 32-word Y coordinate and one binary bit of X, namely ell
with kernel H on the even word space. After the backwards palette
choices, the seed's stem color is transported to something other
than X. The finite palette identity in ConditionalPalette.lean
shows the final Y word is v or p+v, and the X word is p or p+Y.
Tau identifies the two possible joint projections with ell(p);
the other option is only the invertible shear
(Y,b) -> (Y,b+ell(Y)). Thus the image in the quotient has cardinality
at least the full/full E bound. Fixed outside translations do not
change this cardinality. The opposing full branch, unrecoded at the
terminal edge, has exactly its E cardinality in the same quotient.

Those sizes sum to more than 64, so there is a common quotient point.
The carried profile contains the entire coset of X·H above it by
the four independent choices. Match an opposing actual load at
that point, then the marked conservation condition exactly. This
is a full-profile contact certificate, not merely a projected match.

## Consequences for paths, corridors and conditional order

If a common-core path has five branch sites, the first is a genuine
full/full seed and the four later off-arms each support all six marks.
Their high sets span the whole even space, so they supply four
independent choices. Therefore in a no-flow quotient every such
path has at most four branch sites.

More generally each off-arm's attainable highs span the full even
space on its support. The vector-transversal rank theorem gives
maximum independent choice rank
min_J (number of arms outside J + rank of the span of arms in J).
The latter span has dimension 6 minus the number of connected parts
of its support hypergraph, including isolated marks. Consequently
rank at least four is equivalent to requiring each partition into
t parts to be crossed by at least t-2 of the off-arms. Thus a directed
no-flow path from a full/full seed to a full opposing branch admits a
partition into at least three parts with at most t-3 crossing arms
(at most three exceptions). A four-site route has three full
off-arms after the seed, so every other physical off-arm on that
route must be mono: otherwise use its nonzero high as the first
vector and complete with the three full arms.

By the prior all-shape narrow profile theorem the hypothetical robust
no-flow branch-vertex tree B is path or subdivided tripod. It now has
at most four branch vertices when a path. In a tripod arm counts
a,b,c satisfy pairwise sums <=3, so at most five branch vertices
including the center. Thus the suppressed core has at most 12 vertices
and 11 edges; the existing 1,190-unary exact pumping cap restores at
most 13,102 core vertices. Retain the previous exact profile and paired
cuts exterior reduction. The resulting conditional physical-tree
bound is (12+11*1190+2)*21295*26-2 = 7,255,291,678 < 2^33,
verified in ordinary Lean. This is not a search of that order bound.

## Replay

Use C++20, Python 3 and Lean 4.27.0. Run LEAN=/path/to/lean ./replay.sh
to generate all marginal lower tables and independently verify closure.
The C++ finite checker is separate from Lean, which checks the palette
and numerical reductions. No binary files or generated tables ship.
