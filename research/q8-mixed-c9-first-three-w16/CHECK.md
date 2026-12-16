# First three nine-crossing projection slots excluded
 
In the 683-edge square-free Q8 slice with 41 even squares, mixed odd
weights (8,16), and at least nine crossings on every axis, consider a
nine-crossing split with projected weight 16 and boundary size 14 in
the high-odd-degree roster. The fixed marker slots 1, 64 and 68 are
impossible. The first two are excluded by literal crossing patterns
and multiplicities. Four patterns survive the pair-count constraints
in slot 68; the affine decoder yields zero compatible facet pairs.
 
The source-only archive has SHA-256
411bcdc9568ea1fd4a220be8814758638c5f430f64aa69316f4a1846421c3ed4.
Extract and run sh replay.sh in c9-w16-coupled-pilot. Independent cold
replay reproduced all logs, including 240 multiplicity fixtures and
200 literal coface checks. The enclosed PROOF.md gives the exact markers,
necessary constraints and facet-label symmetry check.
 
This does not cover any other marker, projected weight or boundary,
the whole nine-crossing case, the unrestricted extremal problem, or Lean.
