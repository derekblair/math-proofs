# Seven low-odd weight-16, boundary-14 nine-crossing marker slots excluded
 
The mixed (8,16), 41-even-square Q8 case already requires at least nine
crossings on every axis. In its focal nine-crossing branch with projected
weight 16, odd boundary size 14, and one or three odd direction counts,
the following exact normalized markers have no nine-edge crossing geometry:
53, 88, 84, 49, 43, 77 and 80. Their positions in the fixed 92-marker
roster are zero-based.
 
Apply the [four-type necessary component theorem](https://github.com/derekblair/math-proofs/blob/f44ee3547a80eccb4705ec24156f03634e2a402c/research/q8-mixed-c9-w16-b14-components/B14.md),
then enumerate the corresponding stems and only literal cube-adjacency
perfect matchings of leftover boundary vertices. The seven inputs have
1,843 marked boundaries and 4,675 possible stems. The raw permutation
bound is 141,150; the checked output has zero crossing graphs, so none
reaches the facet decoder or retained-edge tests.
 
The two source-only archives replay from their respective extracted
directories with sh replay.sh. Their SHA-256 sums are:
 
* q8-c9-lowodd-ID53-source.tar.gz:
  79756f47daf26ecb13a63c4e2d1e82e4f677fa4750645e7dc9fb2f248b6e108b
* q8-c9-lowodd-six-source.tar.gz:
  ee79cded3dcfab9b7c47b6c1784470077d494bd21aa2ea424bcd5bbd7a6ec131
 
The exact core code is byte-identical across both. Cold replay reproduced
each scope and log, including independent Q3 literal matching tests and
Q4/Q5 component controls. Sizing of the other marker slots is not a
refutation. The remaining 47 low-odd markers, boundary size 12, other
weights, the full nine-crossing case, and the unrestricted 682 versus
683 problem remain outside this proof. No Lean or priority claim.
