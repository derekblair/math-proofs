# Actual width 49 at order26: deficit18 zero-excess partial extension

All notation, source/trim and queue proofs in PROOF-H7.md apply.
This successor starts only from the exact H7-open rows. It is not a
full D18, unrestricted order26, or Lean theorem.

For H8 the 1,378 actual rows are sorted by weight and split by index
modulo four. A passing row tests all 25,096 legal ordered
median-window models and gives a common split L+8+R=49, with each
model's actual signed core and exterior deadlines verified. The
shards total 13,896,928 new direct width8 passes, 10,891,664 such
model checks, and 2,605,223,170 remaining words. Recompute the
earlier source/trim and four queue rules ONLY within those remaining
H8-open rows: this leaves precisely 1,743,870,466 disjoint accepts.

## Additional disjoint two-anchor criterion
Only shapes other than 1+15 and 16 enter this stage, so it is
disjoint from all of the previous signed source/trim/queue proof.
Choose the target p→q with q the root of a unique large outward
branch. Seat p,q in consecutive positions in a median order of the
49-host. Let m be hidden q-negative mass and r=16-m≥1 the right mass
(including the reserve). Median feedback gives p-left predecessors
≥ceil(L/2), q-left ≥floor(L/2), q-right successors ≥ceil(R/2),
p-right ≥ceil((R+1)/2)-1. To see q-left, include p in its preceding
interval and subtract the single p→q arc; p-right is analogous.

If right capacity r works while charging an extra +1 shortage to each
p-anchored job, set R=2r-1 and L=47-R. Both anchors then have m+8
predecessors in the left lane. Otherwise test right capacity r with
no +1 and choose R=2r, L=47-R; q's left pool has m+7 and p ≥m+8.
Use genuine component caps and ordered prefix occupancy on each
side. If p has any Right work, it is counted in the queue itself;
no favorable empty-reserve assumption. Embed the certified
q-negative forest first on the left using m actual seats, then the
8 p-inleaves fit into p's remaining compatible pool. Fit all right
jobs in the respective right pools. No exterior root restriction
is inherited across subjobs.

The exact signed multiset controller projects hidden mass, attached
leaf count and capacitated original-q degree. The total hidden
class weight divides the enclosing row weight exactly, and the
accepted parts' ratio therefore counts genuine literal choices.
The refined row counts, not the independently reported weaker
size-only variant, give a new 67,561,504 words from 177 H8-open rows.

The exact complete partial ledger therefore certifies
4,815,506,742 of 5,609,297,942 weighted rooted literals, with
793,791,200 uncertified. These are not reversed isomorphism classes.
None of the remaining uncertainty is inferred to be a counterexample.
