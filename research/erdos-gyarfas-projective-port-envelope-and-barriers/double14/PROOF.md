# Sharpness control in the fully double-expanded class

There is a finite connected simple cubic polyhedral projective-plane
map with fourteen vertices outside facial triangles, no 4-, 8- or
16-cycle, and a 32-cycle. Its first triangle quotient is entirely
partitioned into fourteen facial triangles, each with two marks
and one unmarked port. Thus it lies at \(T=14,f=0\), immediately
beyond the companion envelope's excluded \(4\le T\le13,f=0\).
This is not a counterexample to the Erdős–Gyárfás conjecture.

The literal input triangulation has eight vertices, fourteen triangular
faces, and underlying graph K8 minus a 7-cycle on the non-apex
vertices. Take its cubic dual. Its fourteen vertices are all
expanded to triangles, and at each one select a distinguished port
that is not expanded in the second round. Expand the other
twenty-eight ports to triangles, obtaining a graph of order 98.
The script checks face intersections, local links, Euler characteristic,
cubicity, and connectivity at each stage. It also checks the original
graph has exactly twenty-eight facial triangles; thus 98−3·28=14
vertices are outside them. The exact cycle test visits simple paths
with unique minimal starting vertex; it finds none of the three
short powers and prints a literal 32-cycle. This construction is
a reproducible control, not a claim about publication priority.
