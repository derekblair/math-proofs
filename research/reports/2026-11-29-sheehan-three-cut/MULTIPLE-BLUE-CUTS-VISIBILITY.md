# Multiple blue cuts expose every ordinary Hamilton alternate

The [one-cut-per-component interface](TWO-HUB-HALL-AND-AVERAGING.md) can miss a particular alternate at every root, even when both blue factors have equal numbers of components. The limitation disappears when the rooted two-hub method may cut more than one blue edge per component. This restores an exact representation of all ordinary alternates, not a claim that parity forces one to exist.

## Joint forest construction

Let G be a simple quartic graph with two distinct Hamilton cycles H and K, and put F=G−H, F_K=G−K. If H,K are disjoint then K=F and the second cycle is already the blue factor. Otherwise orient any common edge sr as the root edge. At s, which has one H/K-common red edge, at least one incident edge sw of F does not lie in K. In particular sw is shared by F and F_K.

Construct a bipartite multigraph with the cycles of F as left vertices and cycles of F_K as right vertices; every actual physical shared blue edge joins its two cycle labels. This graph has no isolated vertices: if a cycle of F were wholly in K, it would equal K, contradicting the common red edge. If a cycle of F_K were wholly in H it would equal H and again K=F. Choose a spanning forest of the bipartite multigraph, including the edge sw. Regard its physical edge set D as the cut roster. It hits each blue cycle on either side and may use multiple cuts in a cycle. In fact the cut edges can be assumed vertex-disjoint in G: physical shared-blue edges incident to the same vertex would be parallel in the incidence multigraph, so its forest cannot select both. An inclusion-minimal edge cover retaining sw also suffices, because any cycle would allow deletion of a different edge.

Choose an arbitrary starting direction on every F-cycle and F_K-cycle. For each cut d, ask that its head endpoint agree in the final two orientations of its left and right cycles. Relative to the starting directions, each condition is one XOR equation on two orientation bits. The forest guarantees a simultaneous solution, with the head of sw prescribed to be s. Every surviving path in either cut factor has exactly one cut-head vertex: cutting directed cycles partitions them into directed paths starting immediately after the removed edges. The statement still holds for isolated single vertices if arbitrary adjacent cuts are ever permitted, though the forest never creates such cuts. The chosen heads are distinct because a directed cycle has one incoming edge per vertex.

## Two prescribed tree pairs in the same graph

Remove sr and all of D. Add apices a,b with edges ab, ar, aw and b–head(d) for each d in D. Prescribe red degree one at s and b, and red degree two everywhere else; blue degrees are the complements. Edge count is 2|V(G)|−1−|D|+3+|D|=2(|V(G)|+1). Blue cuts are allowed to meet r: the required red degree at r is still obtained by adding ar to its red path.

For either H or K, the red cycle minus sr, plus ar and ab, is the red spanning tree with exactly the prescribed degrees. For its corresponding blue factor, join the surviving paths to b using their unique head anchors, making one tree on the original roster plus b, and attach a as a blue leaf via aw. These are **two distinct prescribed partitions in the same auxiliary graph**, and both are in the ab-red good branch. Conversely every good branch yields a Hamilton cycle of G by the earlier rooted lifting argument: remove apices to leave a spanning path from s to whichever of r,w used its red attachment. Thus if F is not itself Hamiltonian, this expanded method sees every alternate with a shared red edge, rather than losing one to Hall failure. It does not imply that some auxiliary instance has even bad count; the number of good partitions may be three or any other odd number.

The literal 14-vertex alternate from the one-cut obstruction is seen using s=2,r=3,w=0 and five cut/head triples
```text
[[0,2,2],[12,3,12],[4,7,4],[6,8,6],[9,11,9]]
```
Four planted blue cycles are covered, but one needs a second cut in this witness. The replay builds and checks both tree partitions for 594 literal cases, totaling 2,159 cuts; in 240 the anchor set itself includes r.

## All-subset averaging and its exact obstruction

Fix one direction on every planted blue cycle, root sr,sw, and allow arbitrary subsets of some remote directed blue edges (optionally exclude edges meeting r). Always select sw with b-anchor s; orient every other selected edge by its fixed planted head. Even subsets missing a planted component are harmless when summing Berman's rows: that roster may lack the planted tree but every ordered exact-degree row is still even. The planted cycle has odd total multiplicity across all subsets as soon as each remote component has at least one allowed cut, since it contributes once for every nonempty subset of offered edges in that component.

For an ordinary K that uses exactly one of sr,sw, let e* be the unused root edge. In each cycle of F_K choose an arbitrary direction and count the eligible unused edges advertising its forward head or reverse head, m_+ and m_−. A cycle not containing e* needs a nonempty monochromatic set of directions, giving (2^{m_+}−1)+(2^{m_−}−1) choices. The e*-cycle has its direction forced by anchor s; it contributes 2^m where m counts the compatible eligible edges there. These independent factors are an exact good-branch total over all subsets. Consequently its parity is one exactly when each non-root cycle has eligible edges in exactly one direction, and the root cycle has no eligible edge compatible with its forced direction. This includes multiplicities and does not treat each Hamilton alternate as one unweighted term.

There is also a direct determinant collapse for the bad-branch sum. In a fixed bad red core allocation, b's lone red attachment forces its own cut. Every other eligible original blue edge e=x→y which is not red in the fixed core can appear uncut as xy, or cut as the blue anchor by. These are independent binary choices; red incidences are already fixed. In the reduced blue incidence matrix over F₂, summing their spanning-tree indicators uses multilinearity and replaces each varying column by
```text
inc(xy)+inc(by)=inc(bx).
```
The forced red attachment's column is absent. A square reduced incidence has determinant one exactly when the selected labeled edges form a spanning tree. Thus the entire bad parity reduces to a specific tail-star determinant per fixed red state, not to ordinary cap parity. The determinant does not make the aggregate parity uniformly even: for the directed triangles (0,3,6),(1,4,7),(2,5,8) on a nine-vertex rim, root (s,r,w)=(0,1,3), the all-subset good/bad totals are 295/243, or 113/61 if cuts touching r are excluded. The good totals are independently computed by the factor formula, and simple explicit auxiliary tree enumeration also gives the bad totals. Our replay finds some even-bad root/orientation in 37 triangle-factor fixtures (17,856 root/orientation choices); this is evidence, not a theorem that such a choice always exists.

Run `node replay-multiple-blue-cuts.cjs` and `node replay-all-subsets-factor-parity.cjs`. No Lean verification of the general graph statements, novelty claim, or resolution of Sheehan.
