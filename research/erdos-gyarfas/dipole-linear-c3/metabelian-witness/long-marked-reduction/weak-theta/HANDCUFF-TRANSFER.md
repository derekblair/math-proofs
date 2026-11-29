## Periodic zero support and hexagon handcuffs

Let G be metabelian, A=G', H a subgroup, x,y the marks, and F=A/(A∩H) written additively. Assume the three marks give a proper cubic bipartite Schreier graph on right cosets H\G (the proof does not need finiteness of F). Set B=G/(HA), as an abelian marked group; a finite B is specified by its column Hermite basis (a,0),(b,d).

**Voltage and periodic zero status.** At an integral level z=(i,j) fix a representative q_z=x^i y^j. A vertex over z is parametrized by Hb q_z, b∈F. For an oriented step with gain g from z to z', q_z g q_z'⁻¹ lies in A, so the step in these coordinates simply adds this element's class in F. In this unfolded honeycomb chart every integral closed walk returns by translation, with displacement the signed sum of its directed edge voltages. For the hexagon 012012 at z, denote this displacement by P(z). If z'−z belongs to L, q_z'=h a q_z with h∈H,a∈A. The projected transport between the two coordinate systems is affine: Hb q_z'=H(h⁻¹ b h)a q_z. Its linear part is an automorphism of F because h preserves A∩H. Consequently P(z')=0 iff P(z)=0. Changing the chosen starting port within a hexagon also preserves whether its translation is trivial (via conjugation by the prefix map, which is affine in any finite chart with chosen representatives). These arguments do not suppose that x or y act by conjugation on F.

**Two petals.** Take two projected disjoint balanced simple hexagons and a projected simple bridge of length l∈{2,10} between them, avoiding the interiors and the other vertices of either hexagon. One can use the spanning tree of this chart to identify all its fibers: transport along the tree is bijective, and in the original coset coordinates each of its transitions is affine (as in the change-of-coordinate formula). In particular, choose the two port fiber coordinates so that the bridge acts by the identity, and both loop gains are translations a,b; the transport preserves their nonzeroness. If a,b≠0 and a=±b, take one hex circuit in each petal with opposite total displacement, traversing the bridge once each way. Both visits at each port, and both copies of each bridge interior, use distinct fiber states, so this is simple of length 12+2l. If a≠±b, use first petal forward, bridge, second forward, bridge back, first reverse, bridge, second reverse, bridge back. Bridge fiber states are a,a+b,b,0, all distinct; at each port these are likewise the four distinct states. For the repeated first-petal interiors, express both trips as forward paths: their starting states are 0 and b, distinct. For the second-petal interiors, the corresponding starts are a and 0, distinct. A fixed positional prefix is bijective on fibers, so no repeated interior state occurs. Different projected vertices cannot collide. The length is 24+4l. Thus the possible lengths are 16/32 for l=2, and 32/64 for l=10. Without such cycles, every checked handcuff has a zero petal.

**Forcing.** A branch node can be a simple balanced 16-contour of
four faces. If all four gains vanish, it lifts directly to C16;
otherwise select any nonzero face and advance with that gain
known nonzero. At a leaf the certificate produces a checked
handcuff from the current face to an earlier known nonzero face.
Thus a finite complete branching tree either produces a zero-gain
contour or uses the two-petal proof. In either case the resulting
length is a power of two at most 64. The Python checker checks
the exact geometry and the maintained nonzero set; the orbit
conjugation argument and graph lift are written.
