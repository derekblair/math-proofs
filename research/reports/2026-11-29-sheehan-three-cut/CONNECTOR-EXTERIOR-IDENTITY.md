# One fixed hub suffices for the full connector parity alternative

The [connector-tree dichotomy](CONNECTOR-TREE-DICHOTOMY.md) left q−1 arbitrary connector edges to choose. **All of those edges can instead be drawn from a single fixed star centered at the deleted vertex s.** Star rows need not be plant-valid: when a row has odd bad parity but cannot lift the planted cycle, the odd good parity certifies an alternate outright. More generally, the residuals form one exact exterior polynomial identity, and even the plant-valid connector rows span the whole test space. The reduction applies to the full Sheehan problem and is not itself a proof of the conjecture.

## The residual polynomial

Keep the definitions H, blue complement F, red root sr, blue root sw, D of q cut blue edges including sw hitting every blue cycle, and old core C=G−({sr}∪D). Let W be the F₂ incidence space of even subsets of old vertices, with basis e_s+e_v (v≠s); use x_v for its dual and x_s=0. Work in its exterior algebra, written as commuting generators with x_v²=0. For a spanning forest E on V put
```
A_s(E) = product over components U of E not containing s of (sum_{v in U} x_v).
```
Set A_s(E)=0 if E is not a forest. The value of this alternating form on incidence vectors of added links is the spanning tree indicator for E plus those links when their number is |components(E)|−1: the component rows are the reduced incidence determinant of the contracted graph. This also handles parallel, distinctly labeled links.

The two-tree construction gives the identity of degree q−1 forms
```
 ∑ over V-spanning paths P:s→r or s→w          A_s(C−P)
 =
 ∑ over (V−s)-spanning paths P:r/w→z      x_z A_s(C−P).
```
Complements retain v=s, even on the right. The left is the good parity: a red path closes through its root edge, and the blue side is obtained by adding all connector links. On the right, C−P has q−1 components if it is acyclic; evaluation of x_z A_s(C−P) on links T sums over the choice of a marked link incident to z, testing whether deleting the marked link leaves a spanning tree. (It is zero when C−P contains a cycle.) This is the exact bad count in the same gadget. The [Berman two-tree parity theorem, Cameron–Edmonds Theorem 5](https://www.numdam.org/item/10.5802/aif.1694.pdf) applies also without a planted pair, for any q−1 chosen links. The degree prescriptions on red and blue still sum to each vertex's degree, and if infeasible both sides are zero. For q=1 the right side is zero because its old complement has n edges. Evaluating already on the basis stars suffices to prove equality of forms.

Let B_s(D) denote the right form and A_0=A_s(F−D) the plant. A coefficient of B_s(D)+A_0 indexed by leaf set L is exactly the parity of the **nonplant good lifts** for the star of links sy, y∈L. If it is 1, at least one other Hamilton cycle exists even if the plant has no lift at that L. Conversely, if any alternate exists, choose inclusion-minimal blue support and the root/cuts as in the connector-tree dichotomy. The common joining tree for the plant and that alternate has exactly those two good lifts. Therefore B_s(D)+A_0 evaluates to one there, and so has a nonzero coefficient in the basis of fixed-center star leaf sets.

This gives an exact reformulation for an arbitrary planted cycle: there exists an alternate **iff** some root and cut D has B_s(D) ≠ A_s(F−D). In this test the bad polynomial needs only punctured paths with forest edge complement. Grouping by that complement's partition Π, its contribution is (sum of terminal x_z with multiplicities mod 2) times A_s(Π). One can reduce this terminal vector modulo the span of the indicator rows of parts not containing s because every such row squares to zero in its own product. In particular a terminal vector constant on each noncentral part and zero on the central part vanishes outright. More generally any linear substitution of variables for which the planted component rows retain rank q−1 but the residual sum vanishes certifies an alternate. These are targets for analyzing cancellations, not assertions that a suitable substitution always exists.

## Plant-valid tests do not lose any exterior information

For any partition A of n vertices into q parts, the wedges of q−1 physical links that induce a tree on A span the entire Λ^(q−1)W. Choose representatives r_i with r_0=s in the central part. A basis of W consists of the q−1 representative links w_i=e_s+e_{r_i} for i>0 and the internal vectors k_v=e_v+e_{r_i} for every nonrepresentative v in part i.

For any basis wedge, fix its chosen b representative links, forming a forest on the q parts, and contract them. Each remaining wedge factor is an internal vector, represented by a token in the contracted part of its vertex v. There are q−b−1 tokens on q−b nodes. If zero, the chosen links already form the tree. Otherwise there is an oriented tree with these token multiplicities as its outdegrees: choose a root with a positive token count, prescribe degree equal to its count at the root and count plus one elsewhere, realize that positive degree sequence by a Prüfer word, and orient away from the root. Assign each outgoing edge to one token at its tail.

For the token at v inside original part i, choose a fixed target vertex a of the corresponding child supernode. Its vector k_v is (e_v+e_a)+(e_{r_i}+e_a). Either choice projects to the same original part pair. Expanding the wedge over all binary choices gives a sum of plant-valid physical link lists: the projected tree after contracting the fixed forest is the prescribed token tree. Thus every basis wedge is in their span, including those consisting entirely of internal vectors. This is also a constructive translation from a nonzero coefficient to a plant-valid nonzero evaluation if desired, at possible exponential cost. The span is not an independence statement about the distinguishability of individual Hamilton cycles.

## Replay and limitations

`node replay-connector-exterior.cjs` builds old-core paths directly on 360 root/cut fixtures (90 with a minimum blue-support nonplant Hamilton cycle found by literal enumeration). It compares the entire exterior-polynomial identity with 7,275 basis-star and 4,320 arbitrary link-tuple evaluations by direct spanning-tree tests, including repeated links. It independently verifies full span on all 277 partitions of sets of 2 through 6 vertices over 21,154 plant-valid rows. This is a finite replay of the general paper proof; neither is an end-to-end Lean proof or a claimed prior-art determination. The hard remaining step is to separate the planted product from the residual sum for at least one cut of every graph.
