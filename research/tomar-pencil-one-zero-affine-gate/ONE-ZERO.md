# Exact affine gate for the 0112 pencil layer

Fix a completed two-zero incidence configuration in the all-pencil
profile, not merely its zero-edge packet partition. Every literal
point t in each depth-two group U has met six distinct zero points
on its three 0022 lines. The remaining three zeros give exactly
three named slots for the 0112 lines through t. The singleton colors
on each such line must be the two labels complementary to U. Taken
over the six U, there are 54 slots in total.

Index the three literal points of each singleton color and depth-two
group by F3. Write p<q for the two singleton colors of one type U.
In a slot (zero z, depth-two point t), write x and y for the F3
indices of those singleton points, respectively. Each pair of
singleton indices occurs exactly once in these nine slots, and
each pair (x,t) and (y,t) likewise occurs exactly once. This is
exactly a Latin square y=L(x,t). Every order-three Latin square has

    y = a_U x + b_U t + c_U,     a_U,b_U in {1,-1}, c_U in F3.

One can prove this by writing each row as an affine permutation:
distinct slopes would make two rows agree somewhere, so all slopes
coincide, and the three row offsets themselves form an affine
permutation.

It suffices to require x distinct in the three slots of each t.
The affine formula then forces y distinct as well, and the nonzero
b_U forces each (x,y) pair to occur once across all t. Jointly,
for every pair (z,p) of zero point and singleton color, the slots
incident to that pair must use all three literal singleton points.
There are exactly three such slots before assigning the indices:
if d_i(z) is the degree of z in two-zero packet i, it forbids
d_i(z) choices on each side of packet i, and exactly one side contributes
to color p; thus their summed deficit is 9-sum_i d_i(z)=3.

For three F3 elements, being pairwise distinct is equivalent to
their sum being zero and the first two being unequal. Therefore the
one-zero extension is exactly a disjunction over the coefficient
signs of affine systems with disequalities, no geometric relaxation.
Use one x-variable per slot, and express y through the affine
formula. Use 18 sum equations for the depth-two points and 36 sum
equations for the zero-singleton pairs, together with one inequality
for each equation. The two-zero lines are fixed, and a satisfying
assignment gives and is given by an extension of the 0112 layer.
It does not yet choose 1111/interior lines or auxiliary resolutions.

## Normalizing the singleton names

An affine relabelling s_p x + d_p of each of the four singleton
groups is permitted because no singleton point (nor any assigned
label) appears in the fixed two-zero layer. Take the three types whose
singleton edge is incident to color 0. Their edges form a rooted star
in K4 so we may simultaneously set their a_U=+1 and c_U=0:
keep the coordinates at the root, then choose the scale and
translation at each other endpoint to cancel the old slope and
offset. This does not touch depth-two indices or zero points.
The remaining three signs a_U are free, as are all six signs b_U.
Only 2^9=512 sign patterns need be tried. The other three c_U are
linear unknowns (not enumeration choices), so each has 57 variables
and 54 linear equations/54 simple disequalities. The rank/solution
count is not asserted constant. In practice one can eliminate each
third x-variable in the three-slot rows first, leaving 36 slot
coordinates and the three free constants, using only the 36
zero-singleton sum equations as the main linear system.

These are decisions of one incidence layer only. Neither failure of
some signs nor success of the full local system settles whether a
projective-plane configuration exists. The later interior and
orthogonal-resolution conditions must be imposed.


Independent literal controls compare all 12 order-three Latin
squares with the affine formula. For all eight literal states
of the named symmetric two-zero fixture, they compare 3,456
local candidate sets in total, find a full one-zero incidence
extension and reproduce the star gauge and every local
sum-and-inequality constraint on that extension. This is not a
census over the 3,177,800 earlier two-zero configurations.
The separate Lean finite field checks verify only the
triple criterion, local gauge, and Latin uniqueness.
