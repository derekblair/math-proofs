# Weight-16 boundary-12: no crossing degree above five
 
In the mixed (8,16), E=41 Q8 slice with at least nine crossings on
every axis, assume a focal nine-crossing split and projected weight
16. The previously excluded boundary-14 cases leave boundary 12.
A census of the permitted closed-neighborhood code shifts gives
1,441 marked boundaries, of which 1,123 satisfy necessary bipartite
degree parity (565 of split 3/9 and 558 of split 5/7).
 
* **Degree at least six:** A degree-seven center would need all seven
  neighbors in the boundary, but no mask has that stencil. There are
  22 possible degree-six stems. Two literal matching enumerations find
  16 crossing graphs, each forcing at least 27 crossings on one
  original axis. That is impossible: the other seven axes contribute
  at least 63 of the total 82, so an axis has at most 19. No further
  decoding is needed. The surviving B12 cases have degree at most five.
* **A first split-3/9 pilot:** Eight bounded markers, 83, 73, 78, 14,
  28, 31, 6, and 43, give 108 actual parity-valid crossing graphs of
  degree at most five. Their coface supports all exceed 32, so there
  is no facet run or unsupported case in these eight slots. This
  does not cover the other split-3/9 markers or the split-5/7 branch.
 
The three scoped packets below reproduce the census, stencil, exact
matchings, and controls. The first runs census.py and control.py and
compares their exact logs; the two source-only matching packets use
sh replay.sh. Cold replay passed all three.
 
* q8-mixed-c9-w16-b12-design.tar.gz:
  6a80841e51b55879a8b58471d1155443f4abfb3d67d45795b4686e9c84d00756
* q8-b12-degree6-source.tar.gz:
  5b1cf3ccd1a7d3e5b714d33ae43f8b31a99e322386d660e55c3b3c281c174027
* q8-b12-parity39-pilot-source.tar.gz:
  d26cd935b0237b9b72813df36d9c5beb750d24fe6886b142d79329428bdc829b
 
Full B12, other shift weights, the full nine-crossing branch, and the
unrestricted Q8 problem remain open; none of this is a Lean certificate.
