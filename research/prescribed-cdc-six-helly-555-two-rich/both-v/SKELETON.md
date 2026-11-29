# Structure of the three-size-four projection exceptions

Two complete V arms each miss one distinct label; write x and y
for these omissions. Their third arm contains both. If the third
arm contains other marks, group them into z. This preserves the
actual x,y load projection and yields a genuine rooted three-label
profile. The three exceptions to arbitrary mixed V deficits have
packed point sets {6,7,9,11}, {6,7,12,15}, {9,11,12,15}.
The first has p_x+p_y constant, the second p_x constant, the
third p_y constant. The reachable profile's horizontal affine
difference span is E_X+E_Y for the two root-child supports, by
the separately verified graphical affine-hull identity.
Therefore no child contains marks from both sides of the relevant
fixed-coordinate cut. The two children have supports {x,y}|{z},
{x}|{y,z}, or {y}|{x,z}, respectively. For the two-label child,
the literal four possible color sets of sizes 2,3,3,4 yield
root profile sizes 4,6,6,8 when forked against a mono child on
the disjoint third label. Thus it must be the size-two child.
Its zero horizontal direction forces its own children
monochromatic with the two different supported labels.

Consequently the literal uncollapsed arm has a three-leaf rooted
skeleton whose x and y branches are individually monochromatic,
and whose last branch may have arbitrary internal substructure
on the other actual marks. Its two private singleton cut costs
are one: a single branch stem isolates each and any nontrivial
partition with fixed parent needs at least one crossing edge.
This is a local structural reduction, not an all-six theorem.
The finite pattern controls are checked in ordinary Lean.
