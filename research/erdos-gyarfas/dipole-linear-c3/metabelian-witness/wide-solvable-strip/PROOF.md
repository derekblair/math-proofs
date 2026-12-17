# Dyadic cycles through successive abelian kernels with a wide marked abelianization

Let G=⟨x,y⟩ be a finite solvable group of derived length d≥1. Write a,b for the images of x,y in G/G′. Suppose the only relation a^i b^j=1 with |i|≤W_d and |j|≤2 is (i,j)=(0,0), where

    W_d = (8^d + 5·2^d)/6.

Then the regular cubic bipartite dipole with marks 1,x,y contains a simple dyadic cycle of length at most 16·8^(d−1). In fact the same conclusion holds on right cosets H\G for d≥2 whenever H is contained in the last nontrivial derived subgroup G^(d−1). For the regular statement there is no assumption on odd order. Every finite odd-order group is solvable by the [Feit–Thompson theorem](https://msp.org/pjm/1963/13-3/pjm-v13-n3-s.pdf), so the theorem covers such groups when the same marking condition holds. It does not claim the result for all solvable markings. This extends to derived lengths beyond two and to groups outside the normal-2-by-metabelian class.

## The base cycle and open ports

Use coordinates (shore,i,j) in the regular abelian model, with the marks 1,x,y adding (0,0),(1,0),(0,1) from L to R. An explicit 16-cycle, in order, is

    L(0,0), R(0,0), L(−1,0), R(−1,0),
    L(−2,0), R(−2,0), L(−3,0), R(−3,1),
    L(−3,1), R(−2,1), L(−2,1), R(−2,2),
    L(−2,2), R(−1,2), L(−1,1), R(0,1).

It closes back at L(0,0) along the y-edge. Its coordinates stay between i=−3 and i=0 and 0≤j≤2. Its left port L(−3,0) has R(−3,0) absent from the footprint, and the right port is L(0,0). The assumed absence of marked relations makes all distinct positions on the same shore distinct in the actual abelianization. At later levels a cycle may visit multiple vertices over one abelian position. Its footprint in the strip still has left and right ports at its horizontal extrema, both on L at j=0, and lacks the R position at its left port.

## Lifting one layer

Let E→Q be one quotient by a normal abelian subgroup, with the regular marked graph on Q. Suppose Q has a dyadic cycle C of length L with the stated strip footprint, width W, and two open ports on the left shore. Let p be a chosen actual right-port vertex on C and q a chosen actual left-port vertex. Starting at p, take L edges alternating the forward x-edge and the backward 1-edge. This is a path P ending at a vertex p x^(L/2) of Q. Let D be the left translate of C sending q to this endpoint. It shifts the abelian footprint in the positive i direction by W+L/2, with no vertical displacement. Thus the two cycles have disjoint footprints. The bridge projects strictly between them apart from its endpoint positions. Its last R vertex is the missing R position at D's left port. No bridge interior lies on either cycle. These facts hold in Q whenever the combined strip of width 2W+L/2 injects by markings on each shore.

Let A be the loop once around C, starting at p. Let B be P, once around D, then reverse P, also based at p. Their returns act as translations a,b on the abelian fiber over p and therefore commute. For a regular lift this follows because the return words lie in the normal abelian kernel. It also holds for the final coset lift when H lies in that kernel. With representative g of a fiber, its points correspond to the quotient of the abelian kernel by g⁻¹Hg, and a return word acts by translation. If either return is zero, lift its own cycle directly. A translated copy may be rebased so the footprint has the same normal coordinates.

If a and b are nonzero and a=b or a=−b, use A B⁻¹ or A B respectively. It closes and has length 4L. Otherwise use A B A⁻¹ B⁻¹. It closes by commutativity and has length 8L. To check simplicity in the latter case, the four traversals of the bridge correspond at p to four translation offsets 0,a,b,a+b. These are distinct exactly under the stated inequalities. The two traversals of C, compared in the same orientation, start at offsets 0 and b, and the two traversals of D start at the images under P of offsets a and 0. Distinct starts at a corresponding position remain distinct by bijective prefix transport. The only coincidences among the projected components are the joining endpoints, and those have the same four-offset distinction. In the 4L case, each cycle is followed just once and the two bridge traversals have distinct offsets 0 and a. For a direct lift of one cycle, simplicity follows immediately from its simple projection.

Both combined cases project exactly onto the union of the two cycle footprints and the bridge. The first copy's left port and the second copy's right port are still open, and the new width is 2W+L/2. If one cycle lifts directly, the old width and length suffice.

## Iteration and the quantitative condition

Start at G/G′, where the base footprint has width 3 and length 16. Then use each map G/G^(i+1)→G/G^i, whose kernel is abelian. The final step can instead land in right cosets by H≤G^(d−1), since the previous quotient graph is still regular and the final fiber action described above is valid. The regular case d=1 is the base cycle.

After i−1 lifts the cycle length is at most 16·8^(i−1). The width bound W_1=3 and W_(i+1)=2W_i+8^i is therefore sufficient for all footprints and candidate bridges. Its closed form is the W_d stated above. The strip relation condition makes every distinct abelian position on a fixed shore distinct in all these verifications. Lifting itself is exact between the regular group quotients, or at the final nonregular coset step. Thus the procedure proves the bound at arbitrary finite solvable derived length under the explicit marking condition.

## Verified example beyond the earlier group class

In UT₆(F₃) let X have ones on every first superdiagonal position, and let Y have ones only in positions (0,1) and (2,3), with indices starting at zero. Let P=⟨I+X,I+Y⟩. It is a finite 3-group. The entry (0,5) of [[x,y],[[x,y],x]] is 1, so P″ is nontrivial. Its third derived subgroup is trivial because commutators double the first potentially nonzero superdiagonal index. Thus its derived length is three and it is outside the normal-2-by-metabelian theorem.

Use G=P×C₁₀₁² and marks (x,1,0),(y,0,1). These generate the product, since raising each marked generator to the 3-power order of its matrix component isolates a generator of the corresponding cyclic 101-factor. The marked strip relation condition holds by projection to C₁₀₁² and W_3=92. The independent direct matrix replay begins on the mod-101 strip and lifts along truncation depths 0,1,3,5. Each induced kernel in this chain is abelian. The actual lengths are 16,16,128,512 at widths 3,3,14,92. It verifies closure and all 512 distinct vertices in the finite marked graph, as well as the second-derived commutator above.

Run `node verify_ut6.js` for the explicit 512-cycle and `node verify_voltage.js` for an independent exhaustive voltage-graph control of the bridge combinatorics (8,565 cases, including noncyclic and even fibers). This is a written construction and exact replay, not a full end-to-end Lean theorem.


## Comparison and composition

Burkhart's [ordinary Cayley graph theorem](https://arxiv.org/html/2611.05060v1) uses a symmetric figure-eight lift through abelian kernels. That is related commutator algebra, but an ordinary figure eight with two cycles meeting at one vertex cannot be a subgraph of this cubic dipole. The two disjoint cycle copies, equal-length connector, and port recurrence are the ingredients used here. We do not claim the figure-eight principle itself as novel.

The [normal 2-subgroup lift](../normal-two-transfer/PROOF.md) composes with this construction: if the quotient marked group by a normal 2-subgroup satisfies the strip theorem's conditions and its coset graph is in the stated scope, any quotient dyadic cycle lifts through the subgroup. Its length increases by at most the size of a quotient fiber and remains dyadic.
