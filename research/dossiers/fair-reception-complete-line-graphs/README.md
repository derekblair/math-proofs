# A four-point seed for fair reception in complete line graphs

December 8, 2026. Written result with exact authored controls. No Lean or publication-priority claim.

Let L(K_n) be the graph whose vertices are edges of K_n, adjacent when they share an endpoint. Use the fair-reception number gamma_F of Brešar and Rall, not the different fair dominating set parameter often denoted fd. A family of disjoint nonempty cells is fair if for each set D externally dominating a set of unoccupied cells, the number of selected vertices beyond one per occupied cell is at least the number of targeted cells. Equivalently, writing t for the number of cells hit by D and h for the number of unoccupied cells wholly dominated by D, fairness is |D|−t≥h.

**Result.** For n≥4, gamma_F(L(K_n))≥ceil(n/3). Equality holds at n=4,5,6,7,8 and 10. In particular the values at n=7,8,10 are 3,3,4.

## Lower bound: one K4 block and disjoint triangles

Reserve four points of K_n. On them use two cells: the three edges of a star and the three edges of the opposite triangle. Partition the other points as far as possible into disjoint triples, using each triple's triangle edges as one cell. All other edges are outside the cells. The number of cells is 2+floor((n−4)/3)=ceil(n/3).

Fix D. From it remove one anchor edge in each occupied cell, leaving E. Suppose h unoccupied cells are externally dominated. On any targeted disjoint triangle, D's endpoints must hit at least two of its three points (a vertex cover of a triangle). No anchor can contribute any endpoint in an unoccupied disjoint triangle, so E supplies both.

There are three possibilities for targets in the K4 block:

- Zero targets require no special charge.
- One target needs at least one endpoint of E inside the four points. At most one anchor can lie there (from the other cell), and it alone cannot dominate the target: a star edge hits only one point of the opposite triangle, whereas a triangle edge leaves the star center and one leaf untouched.
- Two targets mean the endpoints of D cover every edge of the K4, so at least three distinct local points are needed; there is no local anchor, so all three are supplied by E.

The targeted cells therefore require at least 2h−1 distinct endpoints of E in disjoint point blocks (if none is in the K4 block, they need 2h). Since |E| edges supply at most 2|E| endpoints, |E|≥h in all cases. This proves fairness for every D.

## Upper bounds and exact values

Ordinary domination of L(K_n) requires edges covering all but at most one of the original points, so gamma(L(K_n))=floor(n/2). Every fair reception has size at most gamma by testing a minimum dominating set D. Thus the construction is sharp at n=4,5,7.

For even n=2m≥6 we have the sharper upper bound gamma_F≤m−1. Suppose a fair reception had m cells and left an edge e outside the cells. A perfect matching of the 2m−2 original points outside e is a set of m−1 line-graph vertices dominating everything except e. If it hits t cells it externally dominates the m−t others, violating |D|−t≥m−t. So the cells must partition the full vertex set.

Completing those m cells preserves domination number: any dominating D in the completed graph externally dominates its unoccupied cells in the original graph, since only within-cell edges were added. Hence the same inequality forces |D|≥m. But L(K_{2m}) is edge-critical for domination. Each missing adjacency connects two disjoint edges e and f of K_{2m}; adding it lets e and a perfect matching outside the four endpoints dominate the whole new graph in m−1 vertices. Thus a preserving completion adds no edges.

There is no partition of L(K_{2m}) into m cliques. An intersecting family of 2-sets is either contained in a star or contained in a triangle: for intersecting edges ab and ac, an edge omitting a must be bc, forcing all family edges into that triangle. If a partition uses t star cells with collectively t'≤t different centers, among the remaining s=2m−t' original points each of the binom(s,2) edges must be in a triangle cell, at most three per cell. The clique count is at least t+ceil(s(s−1)/6), at least 2m−2 because ceil(s(s−1)/6)≥s−2 for all nonnegative integers s. This exceeds m for m≥3. Therefore the even upper bound holds. At n=6,8,10 this upper bound matches the construction.

## Reproduction and prior work

Replay the exact finite controls from this directory:
`node check.cjs > /tmp/fair-line.log && diff -u check.log /tmp/fair-line.log`.

The code checks every edge set of size less than the claimed reception size on each n=4 through 13, totaling 1,597,897 sets. Larger D cannot violate fairness because t+h is at most the reception size. These controls are not needed for the written lower or upper bound.

[Jennifer M. Tarr, Domination in Graphs, USF 2010, Chapter 3, pp. 40–42](https://digitalcommons.usf.edu/etd/1786/) gives the disjoint-triangle lower bound floor(n/3), a +6 transfer, and discusses improving the upper bound; her Lemma 3.1 proves even-case edge-criticality. [Brešar and Rall](https://doi.org/10.1002/jgt.20366) define fair receptions. The even omitted-edge obstruction was independently discussed in this research and is repeated explicitly. The December 8 literature check was bounded, not a priority determination. This result does not determine all n or resolve the Cartesian-product Vizing conjecture.
