# Complete two-case overlap-one facet decode for marker 67

The preceding crossing packet (SHA256
442bd0d847230ce0751eb9173fb33415881623b4f80fa291e6d6bdc05a5ecb32)
accounts for all 84,408 expanded raw permutations in marker 67
(W16/B12 5/7 focal c9, with the earlier signature exclusion).
Only two overlap-one orbit representatives remain, covering 24
eligible crossings. Their exact crossing lists are in crossings.log.

For a crossing C, D=dC is the symmetric difference of the two
facet sets. Here |D|=30 and the facets have 32 total incidences,
so the lower facet F0 must be an arbitrary subset of D plus
exactly one square outside D, the common overlap. The lower
facet is subject to binary cube-cocycle and diagonal-degree
syndrome equations. This is the same exact affine model as
for ID59 (decoder archive SHA256
0a8fc1ee3be4e8d2ebda99ee70a5b4c108dbda7ebf7c040c46ba9e797ce595fa).
The replay independently rebuilds all 672 incidence columns
by iterating literally over columns incident to each cube and
diagonal-degree row; it checks the RHS by directly evaluating
the marker and crossing-degree contributions at each vertex.

For each representative, reduce the target and every outside
column modulo the span of columns indexed by D. An overlap
square can occur only when its reduced column equals the reduced
target. Check all 642 outside columns for each representative
and cross-check the full resulting state roster with the prior
decoder. Both cases complete, zero outside hits, zero inside
kernel dimension, no caps or states. This excludes all eligible
crossings by the prior orbit bijection, and so marker 67 in
the stated scope. It does not imply an unrestricted Q8 bound.
No terminal/cardinality search or higher overlap case was run.
