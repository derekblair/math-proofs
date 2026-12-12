# Two exact states obstruct the simplest weighted skew-price certificate

Take the original Euler curvature scale 6-d at a core face of length d.
Allow an arbitrary skew price T(A,B) from any tag A=(d,k) to any tag B,
bounded by |T|<=1; tags need not be grouped. The proposed clean charge is
6-d plus the sum of outgoing prices. The following two radius-one states
pass every exact local mark-consistency and 4/8/16/32 boundary test from
the weighted wheel model:

* A=(3,2), center marks x=011 and shoulder marks y=010, rim tags
  ((63,1),(5,4),(63,2)).
* E=(5,4), center marks x=01111 and shoulder marks y=00000, rim tags
  ((63,1),(3,2),(63,2),(3,2),(63,1)).

If the first state has nonpositive charge, then T(A,E)=-1: intrinsic
curvature is +3 and all three prices are bounded below by -1. Hence
T(E,A)=+1. The second state has intrinsic +1 and two forced prices +1,
so its charge is at least 3-3=0. Thus even allowing clean A faces to be
neutral, the bounded tagged-price method cannot make every other clean
face negative. If an extra proposed large-face capacity constraint
bounds the price of each E-to-63 edge below in magnitude by 4/5, the
second state's charge is at least 3-3*(4/5)=3/5, so even nonpositivity
then fails. The obstruction holds for separate (63,1),(63,2) tags,
not just a collapsed high wildcard.

Boundary cycle tests alone say these are admissible *local* states; this
does not assert they occur in a globally admissible projective map. A
stronger model can couple adjacent neighborhoods, leave additional tags
neutral, or use richer transfers.

There is one useful coupling for tags A and E. If a rim A and E are
consecutive, the number m of marked endpoints on their common edge
must be two: their two-face boundary has size 6 and mark count 6-m;
m=0 or 1 makes its interval contain 16. Thus no rim pattern E,A,E
is possible, as the triangular A would then have all three vertices
marked. Nor can two A or two E be consecutive: they are originally
pentagonal or 9-gonal faces respectively, and two adjacent such faces
produce C8 or C16. Hence every consecutive run of just A and E in a
rim word has length at most three. On a cycle with at least four
positions their combined density is at most 3/4 (excluding the degenerate
fully A/E cyclic word, which would contradict alternation and E,A,E).
This geometric restriction may help relax the coarse high-face prices.
