# Order-seven Heawood marked quotient: finite affine lifting theorem

**Theorem.** Let the cubic bipartite dipole Schreier cover of a finitely generated metabelian group on H\G have marks 1,x,y and marked outer quotient
```
G/(H[G,G]) = Z² / ⟨(7,0),(2,1)⟩ .
```
Assume its abelian fiber F=[G,G]/(H∩[G,G]) is finite. It has a simple cycle of power-of-two length at most 32·|F_2|, where F_2 is its 2-primary subgroup. In particular the bound is 32 on odd fibers. The proof equally applies to the abstract affine chart in §1 with commuting additive wrap automorphisms and arbitrary offsets. It is a computer-assisted Heawood-quotient theorem, not a complete nonregular metabelian or cubic-graph theorem. All counts below have standalone exact replay.

## 1. Integral and canonical chart

The infinite honeycomb has vertices (s,x,y), with shore s=0,1 and integral coordinates. Left-to-right edges of colors 0,1,2 have increments (0,0),(1,0),(0,1). Its quotient by L=⟨(7,0),(2,1)⟩ has vertices (s,r) for r=x−2y mod 7, and marks 0,1,−2. In particular different colors give different neighbors over every residue. The chart quotient is the Heawood graph, as the differences between distinct elements of its three-element mark set exhaust the six nonzero residues exactly once. Distinct left vertices therefore have exactly one common neighbor, the incidence presentation of the Fano plane.

For the actual Schreier graph, put A=[G,G], K=A∩H, F=A/K and q_(x,y)=xmark^x ymark^y (here xmark,ymark denote the group elements). The fiber over an integral coordinate z is parameterized by Hb q_z for b∈F. If an oriented edge multiplies on the right by g, its translation at that coordinate comes from q_z g q_z'⁻¹∈A. Thus every unwrapped integral transition is an ordinary translation. Passing between z and z+ell for ell∈L is affine: choose h_ell∈H with that abelianized displacement and write q_(z+ell)=h_ell a q_z for a∈A; the coordinate identification acts on b by the additive automorphism induced by conjugation by h_ell⁻¹ and an additive offset. This automorphism preserves K since h_ell∈H. The linear part depends only on ell, independent of z (A is abelian), and is multiplicative in ell, so the two wrap automorphisms U,V commute. The affine offsets themselves are not required to commute. In particular the witnesses do not require the action of xmark or ymark to preserve K.

Use representatives q_r=xmark^r, 0≤r<7. Color 0 is the identity on each fiber, and nonwrapped first-color steps r→r+1 also act identically. For any left-to-right edge, let
```
(r′, u, v)  be defined by  r+dx−2dy=r′+7u,  v=dy,  0≤r′<7.
```
The step has affine map b↦U^u V^v b+c for its offset c; the offset of a wrapped first-color or any second-color edge is arbitrary. Reverse traversals use the literal inverse b↦U^(-u)V^(-v)(b−c). This is the chart evaluated in the checker. In the abstract affine version an integral translation chart is recovered by using finite-chart coordinate U^i V^j b over the point z=r+i(7,0)+j(2,1); every unwrapped edge then has identity linear part.

A translation of all outer residues by any element of Z/7 preserves the three edge colors and increments. It gives an isomorphism of the relabeled graph, not a claimed automorphism of an arbitrary affine lift. In the unwrapped chart use representatives along the shifted integer line (r+k,0) before reducing residues. Changing from old finite representatives to these representatives is an admissible affine coordinate change, and the common deck-linear action of L does not change. One may then gauge along the nonwrapped first-color path (the color-zero left/right pairs are identified): its edges are translations in the relabeled unwrapped chart, so choose successive additive origins to make them identities. All wrapped linear parts remain prescribed by the same two commuting automorphisms. Thus reindexing support by its minimum translate stays within the chart class. For an actual Schreier model the same coordinates come by choosing the coset above the shifted base as representative and conjugating its stabilizer.

## 2. Reduction to odd fibers

Every additive automorphism preserves F_2, so quotient every fiber by F_2. It is still a proper affine lift of the same base, with odd fiber. A simple cycle in this odd quotient acts by an affine permutation g on the F_2-fiber over its start. For a permutation order 2^a u (u odd), take the average of any length-u orbit list under g^(2^a); multiplication by u is invertible in the abelian 2-group, and affine maps preserve averages with weights summing to one. The resulting point is fixed by g^(2^a), hence its exact g-period is dyadic and no more than |F_2|. Taking that many laps gives a simple cycle: different positions within a lap have different quotient vertices, and equal positions in different laps cannot coincide by exact orbit period and path-prefix bijectivity. Thus it is enough to prove length at most 32 on odd F. In an odd fiber, 2w=0 implies w=0; this is the only odd-property used in the local charts.

## 3. A thirteen-vertex local patch forces a support rule

Use the positively oriented hexagon 012012 at left origin z; write its return translation in the unwrapped chart as P(z). The same value is obtained by cyclic rotation of the starting point, because all integral transitions are translations. Also P(z+ell)=0 iff P(z)=0, since the identification is affine with invertible linear part. Thus the zero/nonzero support descends to seven residues.

Each outer vertex sees an injectively projected three-hex patch. Its six-edge faces meet pairwise at three spokes incident to the central vertex, and the rest of the patch is a rim with three edge-disjoint arcs of length four. Equivalently it is a weighted K4, with unit spokes and rim edges of weight four. The independent verifier reconstructs the patch from literal edge words at each shore at (0,0), checks its 13 projected vertices are distinct, its edge counts and opposite face orientation on shared edges, and all other patches follow by integral translation. Normalize each spoke's translation to zero by choosing the origin at its tip; direct rim gains a,b,c in cyclic order are exactly the three oriented hex return translations in common coordinates. Traversing a compressed edge lifts to its full path, and interior vertices of different rim paths are disjoint in the base. For repeated use of a single rim arc, check separation at its normalized endpoint: every interior prefix of that arc is a bijection, so distinct endpoint states imply distinct interior states, whether the paths are used forwards or backwards.

The exact 35-node file triad.json proves this conditional alternative:
```
there is a simple dyadic cycle of length ≤32, or
at most one of a,b,c is nonzero, or a+b+c=0.
```
At each internal node a weighted word has total translation zero under the known rank-three integral relations. If it is not simple, two visits at the same branch vertex have equal fiber because a listed collision form vanishes; adjoining that form is the corresponding child. Every possible collision is checked independently; different graph positions cannot collide. At the nine terminal lattices, either a+b+c vanishes or at least two lamps are forced to have order dividing two (so are zero here). No other walk exhaustion premise is used.

The incident face residues at a left center r are {r,r+1,r+3}; at a right center r they are {r,r+2,r+3}, modulo 7. Every pair of distinct faces shares one primal edge, with opposite direction, and therefore lies in exactly two triads, one at each endpoint of that edge. If both faces are nonzero and there is no short dyadic cycle, the sums of the two triads vanish. To compare those equations, lift the shared edge and both incident triads to the same unwrapped chart; the common face terms are literally the same, not merely known to be conjugate. Subtracting identifies the two opposite third face terms. In particular their zero/nonzero statuses agree. The verifier checks all 128 support masks with this implication, requiring no additional automorphisms. The exact numbers by size are:
```
size:   0  1   2   3  4  5  6  7
count:  1  7  21  21  0  0  0  1 .
```
Modulo the seven cyclic translations the nonempty representatives are
`0, 01, 02, 03, 012, 014, 024, 0123456`. This is a necessary support condition, not a realizability assertion for every pattern. As an optional structural check, in the full-support case the two equations read P(x,y)+P(x+1,y−1)+P(x+1,y)=0 and P(x,y−1)+P(x,y)+P(x+1,y−1)=0. They imply P(x+1,y)=P(x,y−1), and hence a three-periodic sequence with zero sum of three consecutive values. The solution below does not need that as a separate premise.

## 4. Exact elimination of all nonempty support orbits

For a support representative, form seed relations local to all 14 centers. Each of its three face circuits is the cyclic rotation of 012012 at that center, with original face orientation. Record each inactive face as a vanishing row. At a center with at least two active faces, record its sum of three rows as vanishing by §3. Every row is a finite formal Laurent combination of the arbitrary edge lamps c: the pair of exponents (i,j) means U^i V^j c. The checker independently constructs literal directed edge affine maps, traces each circuit, and uses the torus-residue formula, not a trusted table of seed coefficients. Face circuits have exactly zero integer winding and hence literal identity linear return. An active face row is nonzero on the actual fiber.

At each certificate node, the known vanishing rows are represented by an integer column-Hermite basis. Adding shifts of a vanishing relation is valid because U,V are additive automorphisms. A row divisible by two in the free coefficient module may be halved when its value is known zero, since F is odd. The checker verifies the exact seed span with finitely specified Laurent shifts and 2-saturation. It validates every branch by exact HNF and checks no unresolved leaf remains.

A tape in the wrapped lattice need only return to its original base residue and shore, not to its original **integer** coordinate. Each tape starts at the zero of its declared start fiber, so even when its linear return is U^i V^j≠I, its endpoint at zero is precisely its affine offset, verified to vanish in the current relation lattice. Similarly every prefix state at that start is its evaluated offset; comparing offsets at equal base positions is valid without comparing their linear operators. Thus no closure or simplicity argument silently assumes away wrap. Any internal collision forces an exact listed offset-difference row (and the next node). A terminal marked inactive certifies that a stated nonzero face row vanishes under the current relations and is contradictory. Every root-to-leaf route strictly enlarges its checked finite row lattice.

| Support representative | Nodes |
|---|---:|
| 0 | 18 |
| 01 | 71 |
| 02 | 33 |
| 03 | 39 |
| 012 | 7 |
| 014 | 5 |
| 024 | 12 |
| 0123456 | 45 |
| **total** | **230** |

Thus every nonempty support is incompatible with the assumption that no simple 8, 16 or 32 cycle exists.

## 5. Zero support and a fully standalone flat proof

If all hex translations vanish, every integral closed walk has zero translation: face boundaries span planar finite cycle flow, by filling bounded simple cycles with hexagons and telescoping traverse directions (general closed walks decompose into such cycles and backtracks). Choose reference paths from one root to every integral vertex, and translate fiber origins along them. That removes every integral edge translation. Deck identifications by L now act on the constant fiber through a commuting action, independent of the integral vertex since all edges above it preserve the fiber value. Any connected component downstairs corresponds to one L-orbit of these constant fiber values. Pick one value; its stabilizer L'≤L gives that component as the ordinary honeycomb quotient by L'. In particular this does not require the original graph to be regular.

A separate literal check avoids relying on any general abelian Haar cycle theorem. The length-16 word 0101012010201212 is integrally closed. All same-shore equal projected interior positions modulo L are exactly three pairs, each with difference (2,1). Therefore if (2,1)∉L' it is a simple C16 modulo L'. If (2,1)∈L', instead take 01210202, an 8-word with integral endpoint displacement −(2,1) and distinct pre-return projected vertices even modulo L. It closes and is simple modulo L'. Together with §2 this proves the claimed bound.

## Replay and scope

`python3 verify.py` uses Python 3 and SymPy's exact integer Hermite normal form (tested against 1.14.0). The supplied tapes are literal proof data and the standalone verifier does not rely on how tapes were generated. It independently recomputes geometry, support masks and translation orbits, all local and wrapped affine expressions, lattice membership, every branch and leaf, and the flat fallback. None of this packet is claimed as an end-to-end Lean proof. The graph reductions and transfer are written above. Nothing is inferred solely from failed or bounded searches.
