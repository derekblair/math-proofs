# An origin trade groups the nineteen- and seventeen-singleton checks

In the seven-dimensional, restricted-polar-rank-four branch
of the 33-site, minimum-cut-twelve, weight-136, rank-eight,
half-distance-158 reduction of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4),
the [ceiling is nineteen](RANK-EIGHT-D158-RANK-SEVEN-POLAR-FOUR-TWENTY-ONE-EXCLUSION.md).
The next finite checks can cover some smaller cases
without a separate search. This note does not claim the
nineteen-singleton searches have finished.

Write $n_0$ for the origin multiplicity and $s$ for the
singleton count. The moments give
$4v=36+8s+16n_0-3g_0$. Thus replacing $(s,n_0)=(19,1)$ by
$(17,2)$ keeps the zero budget $v$ unchanged, for either
remaining quadratic weight $g_0=48$ or 64.

More is true for the unsigned reconstruction. In coordinates
with the bent plane $C$ as the zero sheet, write
$J=(H-L)/2$, where $H=2(X+\delta_0)+L$.
At $(19,1)$ the effective singleton set $S$ consists of
the eighteen nonorigin singletons. Centering the unsigned
data removes the origin singleton and leaves
$T=1_S+2,1_D$ with seven doubletons. A positive origin
singleton, if permitted, is removed from $S$ as well.
At $(17,2)$ the effective set consists of the seventeen
singletons and the distinguished origin site, again of
size eighteen. The original eight doubletons include
the origin. Centering and removing its doubled term
again leaves $T=1_S+2,1_D$ with seven other doubletons.
The centered digit, XOR equation, polar test, palettes
and zero budget are therefore the same. The checker
does not need the marked origin in either reconstruction.

To use the same finite search, the second case must
also satisfy the first search's structural bounds.
Since the origin is a doubleton, every exterior
nonzero $H$ entry has magnitude two; its number $m$ is
even and at most twelve.

- At weight 48, if $C$ contains the origin its actual
  mass bound is twelve. The doubleton there allows at
  most ten singletons on $C$, so $m\ge8$. If $C$ omits
  zero, its mass bound is eleven, and the exterior
  includes one extra entry at the origin, again giving
  $m\ge8$. Thus $m=8,10,12$. The corresponding number
  of magnitude-three entries on $C$ is two, one, or
  zero by the norm equation. A magnitude-five entry
  would cost at least 24 above the plane's baseline
  16 and is not possible at $m\ge8$.
- At weight 64 the sharper mass bounds are ten on a
  plane through the origin and nine otherwise. The
  doubleton on a through-origin plane allows at most
  eight singletons there; an away-origin plane again
  leaves an extra exterior entry at zero. Both cases
  give $m\ge10$, hence $m=10,12$, the two shapes
  admitted to the balanced search.

At weight 48 the centered mass on $C$ is 6, 8, or 10,
with at most two retained doubletons on $C$. To see
this when the origin is on $C$, the actual singleton
count there is $17-m$, and the unsigned contribution
of the origin after centering is one; any other
doubletons are limited by actual mass twelve. If the
origin is off $C$, the actual singleton count there
is $18-m$, and the mass bound is eleven. These yield
the same centered possibilities. The weight-64
bounds give just 6 or 8, with at most one retained
doubleton on $C$.

Consequently the anchor-free size-18 reconstruction
in each nineteen-singleton search covers the matching
seventeen-singleton case with a doubleton origin, once
its exact run has been completed. At weight 64, the
moment inequality leaves no other seventeen-singleton
origin multiplicity, and it excludes counts at most
fifteen outright. At weight 48, the empty-origin and
singleton-origin cases at seventeen still require
separate treatment.

The same comparison continues at the next lower counts. For
a pair $(s,1)$ and $(s-2,2)$, the effective unit count is
$s-1$, the retained doubleton count is $(33-s)/2$, and
the moments agree. If the doubleton origin is on $C$ and
there are $m$ exterior units, the centered mass on $C$ is
$s-1-m+2d$, where $d$ counts retained doubletons there.
The actual mass on $C$ is one more, as it is in the
through-origin singleton case. If the doubleton origin
is off $C$, one exterior unit represents that canceled
location in the centered reconstruction; the centered
mass on $C$ is again $s-1-m+2d$, with no add-back on $C$.
This has the away-origin singleton mass bound. Thus the
same shape-and-occupancy relaxation covers the doubleton
origin at fifteen using the singleton case at seventeen,
and at thirteen using the singleton case at fifteen.
