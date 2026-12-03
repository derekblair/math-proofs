# Regular tetrahedron and prism covers with elementary-five quotient

**Theorem.** Let G have a finite abelian normal subgroup N such that G/N is elementary abelian of characteristic five. Every finite regular G-cover of K4, and of every prism with at least five columns, contains a simple power-of-two cycle. There is no splitting or action hypothesis, and N can have arbitrary parity. A separate four-cell ladder result holds except for one explicit normalized elementary-five quotient profile; the cyclic prism geometry eliminates that last profile.

The normal-kernel hypothesis is inherited by subgroups (intersect with N, then take the image in G/N). It therefore applies on the connected restricted components used below. First factor out the characteristic Sylow 2-subgroup of N, which is normal in G. A simple quotient cycle lifts to a simple cycle whose length is multiplied by the order of its return gain in that 2-subgroup, a power of two. Thus in the projected geometries below it suffices to consider odd abelian N-covers.

## Rank at least two: four literal local barbells

Normalize the standard spanning tree and choose two raw gains independent over F5. In the connected restriction to their two-chord subgraph, the projected deck is exactly F5², with the two gains its standard basis after renaming coordinates. The two-chord subgraph is T(1,2,2) in K4, and in the four-cell ladder is T(1,3,3) or one of the two square barbells, according to chord separation. The packet contains a literal compatible barbell in each of the four projected regular covers. Its two disjoint dyadic cycles and connecting path give a dyadic cycle in every abelian cover by the [barbell lifting lemma](../erdos-gyarfas-all-class-two-covers/PROOF.md). The cycle lies in the original cover. Rank zero uses the abelian base theorem.

## Rank one: all but one projected geometry

The relevant quotient graphs have normalized gain rows of length three for K4 and four for the ladder. Normalize the first nonzero entry to one; there are 31 and 156 rows, respectively. The checker confirms that all are present exactly once.

All 31 tetrahedron rows are covered: 15 compatible barbells, four dyadic subdivisions of the [abelian-resolved singly subdivided tetrahedron](https://itsdavis.com/solved-conjectures/results/erdos-gyarfas-abelian-covers/proof/), and twelve rows in the orbit of one odd-abelian collision certificate. It checks each advertised row change by the indicated permutation of the tetrahedron vertices, followed by tree normalization and multiplication by a nonzero field scalar.

For the ladder there are 135 barbells, 11 odd-abelian collision certificates and nine reflected rows sharing those certificates. The sole row not treated here is the alternating row (1,−1,1,−1). In each collision certificate a node has a known lattice of vanishing chord relations localized at two. A literal dyadic walk closes under that lattice, and any collision between equal-site phases strictly enlarges the known lattice along a verified branch. Odd order justifies cancelling powers of two. Exact determinant and odd index comparisons check all child lattices, so no branch can continue indefinitely. This is the same proof principle as the [earlier elementary-two atlas](../erdos-gyarfas-elementary-two-abelian-kernel/PROOF.md).

## Why the exception cannot block a prism

In the elementary-five quotient cover of a prism, give every cell its consistently oriented face gain (bottom voltage minus top voltage after making rungs identity). In a window of consecutive cells with no wrap inside its spanning tree, the local normalized chord gains are exactly that window's face gains, even when the full top rail has nonzero circular return gain. Thus the rank and row tests just proved apply to every four-cell window. If one such window is not the alternating rank-one exception, it gives a dyadic cycle in the original cover.

If all of them are exceptional, the face gains globally alternate between a fixed nonzero value and its negative. Since the characteristic is odd, closing the cyclic run requires an even number of cells. In particular this is impossible for the pentagonal prism. With at least six columns use a five-cell window: its quotient over the adjacent six columns is the rank-one ladder with row (1,−1,1,−1,1), after field scaling. The separate five-cell barbell replay supplies the desired cycle there. This closes the prism case without asserting the isolated four-cell ladder exception.

## Replay and scope

Run node verify.js in this directory with the accompanying JSON tables. The checker verifies the 187 rank-one profiles, the four rank-two local barbells and the five-cell alternating barbell, 2,392 localized-lattice nodes, and 2,853 exact branches. This is a finite-certificate proof, not end-to-end Lean formalization. The one isolated rank-one ladder row and the general Erdős–Gyárfás conjecture remain outside this statement.
