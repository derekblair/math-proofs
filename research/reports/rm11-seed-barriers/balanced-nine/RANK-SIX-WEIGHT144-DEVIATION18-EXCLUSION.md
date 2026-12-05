# Deviation eighteen is excluded for rank six, weight 144

This is a finite exact exclusion for one deviation in the
rank-six weight-144 case of Lou–Xu–Wang Open Problem 1
(balanced nine-variable nonlinearity 242). It is not a Lean
certificate; the complete rank-six profile remains open.

This note closes zero through three flips. The
[higher flip count report](RANK-SIX-WEIGHT144-DEVIATION18-HIGH-FLIPS.md)
handles four through nine. The surviving low-flip scalar
frontier, indexed by low count m and compulsory count q, is:

| Flips | Affine rank | Scalar pairs (m,q) |
|---:|---:|---|
| 0 | 5 | (18,12), (18,18) |
| 0 | 6 | (18,18) |
| 2 | 5 | (18,16), (22,22) |
| 2 | 6 | (18,16), (22,22) |
| 3 | 5 | (18,18) |
| 3 | 6 | (22,21), (26,24) |

All other low-flip cases fail the exact scalar check.
The pure exterior plane bound and signed four-slice
Walsh checks exclude every mean orbit in the table.
In particular the full-rank zero-flip branch has
23 ordered mean tables and five exact affine orbits,
none admitting even an individual signed row. The
mixed-exterior rank-five zero-flip case at (18,12)
has one orbit and fails the complete six-surplus join.

## Faster support isomorphism screen

For a support S, attach to each nonzero difference d
the number of unordered pairs of points of S with
difference d. At each support point x, record the
multiset of those multiplicities for differences
x-y over all other y in S. An affine map sends
differences by its linear part, so both the multiset
of point records and each corresponding record
are invariant. Combine these keys with the usual
hyperplane intersection counts to reject impossible
isomorphisms early. Two supports merge only after
the explicit affine map passes on every point.

Starting with an affine basis, adjoining one point
at a time and compressing in this way covers every
spanning support. A spanning support larger than a
basis contains a spanning proper subset; hence this
enumeration is exhaustive by induction. In full
dimension six there are 1,292, 2,651 and 5,598 classes
at sizes 16, 17 and 18. The two methods agree by a
joint exact isomorphism check at size 16. The final
augmentation steps process 56,640 and 112,078
distinct candidate extensions.

## Replay

Run **python3 rank-six-144-t18-low-flips.py** with a
C++20 compiler (optional CXXFLAGS=-march=native).
It recompiles **rank-six-144-affine-shapes-point.cpp**
and the previously verified Gram, color-isomorphism
and signed row helpers. The largest scalar censuses
may take several minutes.
