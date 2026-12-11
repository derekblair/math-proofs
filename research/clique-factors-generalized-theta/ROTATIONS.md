# Exact cut rotations for a fixed marking and equal part size

For a supplied cyclic marking denote the number of distinct retained vertices
by n, and suppose r divides n. This is a separate subproblem from finding the
marking: the chosen occurrences are *fixed*. A block is certified by its
traversal segment if between its first and last retained vertices it passes
at most one omitted visit. This certificate need not describe every actual
nearly connected partition, even for the chosen tour and marking.

Number the gaps before the retained vertices cyclically from 0 to n−1,
putting every omitted visit in its gap. Multiple visits can share a gap.
An equal-size partition puts boundaries in exactly one residue class x modulo
r. For any two consecutive omitted visits in cyclic order, let a and b be
their gap positions ordered along that arc, allowing b to wrap beyond n−1.
A block spans this directed pair as interior visits exactly when there is
no boundary in the **closed** gap interval [a,b]. Both endpoints are closed
because at a boundary a visit in that gap ceases to be interior. Checking
only consecutive pairs suffices: any block with two or more interior visits
contains a consecutive pair.

Thus the valid residues are the intersection of the images modulo r of the
intervals [a,b]. When b−a≥r−1 the pair imposes no restriction; otherwise the
image is one or two inclusive ranges in [0,r−1]. A difference array and
prefix sum find the intersection in linear time in the number of omitted
visits plus r. Obtaining the sorted gap list from the tour costs one pass
over the supplied word, or over its compact edge lengths and marked visits.
Zero or one omitted visit makes every residue valid. In the limit r=n a
single boundary can still remove multiple omitted visits in one gap.

The example with four U–V paths each with respectively 1, 2, 2, 2 internal
vertices has nine retained vertices. A fixed marking with two too-close
omitted visits fails the all-cut spacing test at r=3 but admits a rotation
giving three valid blocks. This is an exact improvement of the certificate
test on that fixed marking, not an unrestricted existence algorithm.

Run `python3 rotations.py` for 30,000 randomized repeated-gap comparisons
to explicit cut enumeration and a literal graph witness on the example.
