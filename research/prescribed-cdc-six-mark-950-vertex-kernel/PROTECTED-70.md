# Refinement: seventy protected positions

Retain the setup and terminology of PROTECTED-72-FULL.md, which proves
the degree bound 15, the canonical cuts, and the distinctness of the
singleton low terminals assigned to different high terminals (there "high"
means at least thirteen). Here use high for a terminal with at least
twelve selected optional edges, low for one with at most eleven.
The only use of the ten-cherry hypothesis is the independent 18/17 spine bound.

Consider any three-charge region R of a high terminal, as defined
there. Every terminal whose *label* lies on the region's side has all
its physical neighbors in R. Every terminal on the opposite side
has some neighbor outside R: this includes the charging terminal,
with at least nine selected edges outside R; for all others, no
pendants cross the cut. Thus the set of enclosed labels is
equivalently the set of terminal labels all of whose neighbors lie
in R.

Let u be an enclosed high terminal. Every three-charge cut at u
uses one internal tree edge inside R: it splits three selected u
neighbors from some others while all are in R, and R is connected.
The resulting half-tree region either lies properly in R ("inward")
or contains the whole complement of R ("outward"). The outward
ones are nested since they intersect in the nonempty complement of
R and cannot cover the whole tree: covering would contain all the
u-neighbors in two sets of three although u has at least twelve.
Thus all outward regions charge the same three u edges. The
remaining distinct triple charges at u can be represented by
strictly inward regions, which are pairwise disjoint. An inward
region encloses only labels enclosed by R, omitting u.

Every three-charge region of a high terminal contains a low label.
Otherwise all labels in R are high, and there is at least one
label in R. Choose one, u. Since u has at least twelve chosen
edges, at least two of its three-charge sets are distinct by the
covering argument in PROTECTED-72-FULL.md. At least one is inward,
and its strictly smaller region still encloses at least one label,
all high. Repeat; finite descent is impossible.

More generally, a high u inside R with thirteen or more chosen
edges requires at least two distinct inward regions, giving two
distinct low labels inside R besides u. It follows that a region
with two labels cannot contain a terminal of degree at least
thirteen, and a region with three labels containing such a
terminal must have both other labels low. Also a two-label region
cannot contain two highs: an inward region for either high must
enclose the other label (and a low).

Now count the selected edges. With no high the bound is 66. In
maximum degree twelve, a degree-twelve terminal gives two disjoint
regions each containing one low, so the total is at most 70.

In maximum degree thirteen, let r count the degree-thirteen terms.
If r=1, that terminal forces at least three lows, giving total
at most 72+1-3=70. If r≥2 and one degree-thirteen label belongs
to a three-charge region of another, that region has size at least
three. As the charging terminal has at least three distinct
disjoint regions among five other labels, the sizes must be
3,1,1. The two other labels in size three and both singleton
labels are low, leaving only the two degree-thirteen terminals
high and giving at most 70. If no degree-thirteen label belongs
to one of another's regions, every degree-thirteen terminal's at
least three regions cover at most four labels, giving at least
two singleton lows each. Distinctness of singleton low assignments
from PROTECTED-72-FULL.md gives at least 2r lows in this case;
the total is at most 72+r-2r≤70.

In maximum degree fourteen, the degree-fourteen mark needs at least
four regions. There is at most one degree-fourteen terminal by the
earlier 72-bound proof (each requires three distinct low labels).
If there are at least four singleton low regions, a degree-thirteen
mark would need its own distinct additional singleton low, impossible
among six labels; then the sum is at most 14+4*11+12=70.
Otherwise the region sizes are 1,1,1,2. The two-label region cannot
contain a degree-thirteen label and cannot contain two degree-twelve
labels. Hence the total is again at most 14+4*11+12=70.
In maximum degree fifteen all other labels are low by the
five-singleton restriction, giving 15+5*11=70. This completes the
bound without any assumption about degree parity.
