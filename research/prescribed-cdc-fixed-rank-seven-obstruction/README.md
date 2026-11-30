# A selectable rank-seven cube need not lift a zero quotient syndrome

This is an obstruction to a proof shortcut, not a counterexample to the
prescribed-CDC conjecture. Use a literal robust B=1 center whose arms are
the right combs A, A, C:
 
    A = [0,0,1,1,3,2,2,4,5]
    C = [3,3,4,4,0,5,5,1,2].

Their exact smallest marker-separating cut has size 4. Their exact
Klein-four sum has 1,360 balance contacts; they do have a flow. On the
arms use three distinct stem colours 1, 2, 3. For each arm let its Kempe
space be the span of its closed paths in the two colours other than its
stem; switching any subset leaves the stem fixed and changes the
marker load along the stem colour axis.

Fix the following three attainable Kempe subspaces. Direction masks
are six one-bit marker words (A-axis pair 3, for example, is e0+e1).

    Stem colour 1, A arm: span{3,9,20}, dimension 3.
    Stem colour 2, A arm: span{9,20},   dimension 2.
    Stem colour 3, C arm: span{12,36},  dimension 2.

The latter two marker subspaces intersect trivially, so after
embedding along their stem axes the joint direction space has
dimension seven. Their words in the 12-bit packed Klein representation
are [5,65,272,130,544,240,3120]. The relevant parity-total-zero space
for the central sum has dimension ten, hence the quotient has eight
elements. Gaussian elimination gives pivot rows:

    [(11,3075), (9,544), (8,272), (7,130), (6,65), (5,51), (2,5)].

A cube base is compatible only if one actual colouring of that same
arm realizes both its load and a path span containing the designated
subspace. In the listed quotient the three exact compatible load
images are respectively {1024}, {1027,1033}, and {24}. Their sumset is
{17,27}, not containing zero. If the compatibility filter is dropped,
the images sum to {0,10,17,27,1025,1035,1040,1050}, the entire central
quotient. Thus even unconditioned surjectivity cannot justify lifting
to a chosen physical rank-seven cube. Conversely, this example does
not rule out choosing the spaces jointly with a compatible base in
order to make a zero lift.

The Lean file traverses the two child colour orders at each actual
physical fork, tracking both the exact marker word and the ranks of
its literal two-colour components simultaneously. The recurrence tracks
the endpoint of the single open path or a sentinel if closed; when two
open paths join, append their direction. The method selects nothing
from the independent marginal distributions. It exhaustively checks the
quotient comparison, cut and contact controls with Lean 4.27.0 native
decision procedures.

Replay: LE=/path/to/lean ./replay.sh.
