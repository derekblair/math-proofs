# Exactly one contaminated pendant remains in the robust isolated type

This corollary concerns a robust physical six-mark cubic tree with
ten disjoint actual ordinary K5 pair controls, one isolated rare
mark, and a target with rare load zero. It does not treat every
remaining case or require literal-cherry normalization.

A sister pair is two tagged pendant shafts at one cubic junction of
the suppressed ten-tag hull. The internal junction subtree is a tree
on eight vertices. Its end vertices are the sister junctions, so
there are at least two sister groups, and their terminal shafts are
pairwise disjoint as members of the groups. The selected actual pair
controls have no rare leaves. Thus a sister is contaminated only
when one of its two terminal shafts has a rare-bearing offshoot.
One such shaft can contaminate at most one sister.

Use three earlier theorems on exactly these actual tagged hulls:

1. [Three rare-free sisters](../prescribed-cdc-six-mark-ten-isolated-rare/README.md)
   give every balanced target.
2. [Exactly two total sisters, both rare-free](../prescribed-cdc-six-mark-isolated-rare-two-sister-complete/PROOF.md)
   give robust original zero, and the full-rank witness gives arbitrary
   ordinary balanced offsets in the stated normalized scope.
3. [Two rare-bearing ordinary pendants](../prescribed-cdc-six-mark-actual-rare-pendant-elimination/README.md)
   give every balanced target in the original robust tree, regardless
   of whether their ordinary pairs are adjacent or disjoint.

Consequently a robust original **zero-load obstruction** in this
signature has **exactly one rare-bearing pendant**, that pendant
belongs to a sister group, and the total number of sisters is **two
or three**. Indeed at most one pendant is contaminated by (3).
If no sister is contaminated, there are two or at least three clean
sisters, ruled out by (2) or (1); so the unique pendant exists and
lies in a sister. If there are at least four total sisters, at least
three are clean, ruled out by (1).

The zero-load qualifier is needed for the union of the imported
actual-physical results. The no-pendant matching and six/seven pure
internal packets are independent positive subcases with different
prerequisites; the six/seven pure result does not assume robustness.
The new corollary does not exclude the unique-contamination residual.
`IsolatedResidual.lean` checks the finite counting step, not the
three prior graph results.
