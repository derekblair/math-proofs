# The projected weight-16, boundary-14 nine-crossing branch is excluded
 
In the mixed (8,16) odd-weight and E=41 slice of the Q8 problem, the
[seven-crossing result](https://github.com/derekblair/math-proofs/blob/933c17569dcce7354338892c07431be88f8c369f/research/q8-mixed-c7-closure/CLOSURE.md)
puts all axes at nine or more defect crossings. Fix an axis with exactly
nine. If its normalized projected code shift has weight 16, the complete
14-point odd boundary is impossible: all 92 normalized marker slots
(54 low-odd and 38 high-odd) have been covered disjointly.
 
The exact replay visits 31,321 marked boundaries and 1,522 literal
crossing graphs. It rejects 1,518 graphs by necessary conditions. The
other four have no affine facet state. The four formerly capped marker
slots were sized and searched explicitly; no caps were counted as
refutations.
 
The archived source, all tranche logs, and the exact all-roster audit
are in q8-mixed-c9-w16-b14-full.tar.gz, SHA-256
ee644651082110e7e2279dce395f9bcb862f184f04ef204fee3d4ff937b54ff7.
Extract and run sh replay.sh. The separate BOUNDARY.md proves that
in this weight-16 case the projected boundary can only have size 12
or 14. After this exclusion it must have size 12, so the four marked
vertices all lie in the weight-16 shift. This is a reduction to, not
an exclusion of, the 12-point boundary.
 
Other shift weights, the full nine-crossing branch, unrestricted
682 versus 683, and Lean verification remain open here.
