# Two incoming-leaf deletions: host 59 to actual host 55

The zero-incoming-excess multibranch packets classify 2,019,975 strict
signed outward reversal words untreated by the previous directed-arm
sieve. In the order-31 realization the center p has fifteen incoming
singleton leaves and at least three outgoing branches (including a
reserved singleton). Delete two incoming leaves. For n=29 the
qualifying center has degree at least 16, any other qualifying center
would have degree at least 14, and their degree sum would exceed 29.
The opposite orientation cannot qualify at p because its outdegree
is at most five in the eleven shapes considered. Thus these exact
words remain distinct, strict, and disjoint from the baseline purely
outward successful sieve words and all other deficit rows. The
baseline order-29 lower bound already pessimistically subtracts the
entire finite correction from successes. The prior reconciliation
uses the same pure outward failure allowance 2,340,535 at n=29;
subtract precisely the new 2,019,975 certified strict failures.

## Directed-spine cases

An outward arm starts at p. An exterior left job away from p attaches
at depth i>=1, has order s and certified capacity u<=2s with
s+i<=13, because its original outward branch has order at most 13.
Its width offset 2(u-s)+i is at most 25. The ordinary left width is
2*N_L-1; schedule remote jobs first by decreasing offset and put the
13 surviving incoming p leaves last. A remote prefix has at least
13 units of mass still to serve, or 26 width units of slack, so all
its inequalities hold. The p-leaf constraints follow directly.
Right projection and the arm are unchanged; the actual host is 55.

## Adaptive cases of width at most five with branch order at most ten

Take a successful common split (L,h,R) of host 59 and any actual
median model with its chosen connected core containing p. For a
left exterior job of order s, capacity u, and anchor with c incoming
arcs from the d earlier central positions, the exact queue offset is
t=2(u-s)+2c-d and its width requirement after prefix mass P is
2P+t-1. In particular every exterior p leaf has common offset
t_p=2c_p-d_p>=0 by median endpoint feedback in the subinterval
ending at p. Tightening capacities to a smaller universal bound
only relaxes inequalities. Sort decreasing t by adjacent exchange.

Every exterior left job at p is an incoming singleton. If there
is a remote left job, its anchor lies in an outward branch, and
the remainder in that branch has order at most nine. The proven
capacities 1,2,4,6,8,10,15,16,18 give u-s<=9, so t<=22.
The number m of exterior p leaves is at least 12: besides p and
the remote anchor there are at most h-2<=3 core positions for
incoming leaves. For m>=13, t-t_p<=22<=2m-4. In the case m=12,
necessarily h=5 and all positions are occupied, by p, three
incoming leaves and one outward vertex v adjacent from p. If p
is not last, median forward adjacency forces its successor to be
v, its only out-neighbor in the block. Hence d_v=d_p+1 and
t_p=d_p (all earlier positions are occupied incoming leaves), so
t-t_p<=18+1<=20=2m-4. If p is last, t_p=2, and v cannot be the
immediately preceding vertex due to the arc p->v; thus d_v<=2
and t-t_p<=18. If there is no remote job, deletion is immediate.

Place the p leaves consecutively after all remote jobs with offset
at least t_p. Let P* be the prefix through their last leaf. Earlier
prefixes have P<=P*-m and t-t_p<=2m-4, so their width requirements
are at most 2P*+t_p-5<=L-4. Remove the first two p leaves. All
later prefixes reduce their mass by two and also fit the smaller
width. The right queue and core are unchanged. Incoming leaves
at p are interchangeable by a signed tree automorphism. This
works for every exact central median model at the common split
(L-4,h,R), establishing the actual host-55 theorem for these words.

## Literal control

Use all 413+3+24+4+0 exact low-width misses from the corresponding
order-31 shape sweeps, together with all 1,286 adaptive inputs of
shape 1+13 (excluded from the narrow projection by branch order).
Regeneration and piece checks are as described in the host-57
packet, with precisely identical literal inputs. Decode those
literal types with thirteen, not fourteen or fifteen, incoming
leaves at p; replay exact median models and embedding inequalities
on host 55. All 1,730 pass. This is finite restricted geometry,
not a claim about unrestricted Sumner, Lean, or historical priority.
