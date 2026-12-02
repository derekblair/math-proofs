# One anchor and residual components of size at most four

**Theorem (written reductions plus finite exact verification).** A nonchain poset has a \(1/3\)–\(2/3\) balanced pair whenever deletion of one vertex \(x\) in its undirected Hasse graph leaves components of size at most four. This proves the \(s=1,b=4\) witness slice, not all of vertex integrity five.

The attached part is the connected component of the original Hasse graph containing \(x\). Disconnected components interleave in a fixed number of ways per choice of internal extension, so a balanced pair in one component transfers. Any detached nonchain component has at most four elements; its Hasse graph is a forest or a four-cycle. Forest cover graphs are settled by Zaguia's Theorem 6; a four-cycle is a diamond or a two-level crown, both having exchangeable pairs. Thus one can work in the attached part, unless it is a chain and all detached parts are chains, in which case the full poset is a forest and Zaguia still applies. The primary reference is [Zaguia, The \(1/3\)–\(2/3\) Conjecture for Ordered Sets Whose Cover Graph Is a Forest](https://doi.org/10.1007/s11083-018-9469-0), arXiv:1610.00809v3.

## Stable structural reductions

A type is an isomorphism class of the directed Hasse graph on \(x\) and one attached residual component, with the root \(x\) fixed. All comparisons involving two or more different residual components must factor through \(x\). Two repeated attached types give an order automorphism swapping those components and fixing the other vertices. Each corresponding pair is an exact-half pair; hence it suffices to choose sets of distinct types.

Zaguia calls an incomparable pair very good when it has equal strict downsets and both differences of strict upsets are chains, or the dual criterion holds. By his Definition 5 and Theorem 2, the presence of such a pair implies the existence of a balanced pair. The very-good pair itself need not be the balanced pair.

For a vertex other than \(x\), its anchor status is \(<x\), \(>x\), or incomparable to \(x\). **Stable-pair rule.** If a pair of equal anchor status is very good inside \(x\) and one/two incident components containing the pair, it remains very good after attaching any other components. Every strict comparison with a vertex in any other component must pass through \(x\). Thus the added outside portions of both downsets are identical, as are the added outside portions of both upsets. No old comparison is created by an excursion into a new component and back, because it would have to pass through \(x\) twice in an acyclic directed graph. The old upset/downset differences and their internal comparisons are unchanged.

Consequently discard every local type having such a stable pair. Join two remaining types by an edge when their union with \(x\) contains a stable pair. Every attached part still needing analysis is an independent family in this finite incompatibility graph. Check also for a very good pair in its complete assembled poset, no anchor-status restriction at that last test. All tests are exact on directed reachability.

## Exhaustiveness and census

Enumerate all subsets of arrows oriented forward in a labeled order on \(1+s\) vertices, for \(1\le s\le4\). Every local poset has a linear extension, so this covers every acyclic presentation up to permutation. Transitive-reduce each; try **every** vertex as named root, require the residual graph connected and a root incidence, and take the lexicographically least edge list over all permutations of the residual labels. Restriction to the root and one attached component preserves its true Hasse arcs: an alleged alternative path through another component would have to pass through the root twice. Conversely every assembled family of these rooted types is a true Hasse graph for the same reason.

The catalogue and structural filters give:

| Number of vertices besides anchor in type | All types | No stable intrinsic pair |
| ---: | ---: | ---: |
| 1 | 2 | 2 |
| 2 | 4 | 4 |
| 3 | 19 | 11 |
| 4 | 107 | 32 |

The 49 remaining types have 685 incompatibility edges. Their 3,044 independent sets have cardinality counts \(1,49,491,1156,1030,317\) in sizes 0 through 5. Of these, 2,524 are cyclic (a cycle must be within a single rooted component). The full very-good check leaves 799, on 10 through 21 vertices. Counts by vertex number \(10,\ldots,21\) are
\[
 (1,11,43,58,10,52,140,191,47,64,94,88).
\]

## Exact arithmetic of the 799 remaining cases

For each connected residual component \(C_i\) of an arbitrary (possibly extra-edge) acyclic presentation, compute \(a_i(j)\): the number of orders within \(C_i\cup\{x\}\) with exactly \(j\) component vertices before the anchor. A subset ideal recurrence counts each such order once by next available vertex. Given any anchored order on the first \(N\) residual vertices with anchor prefix size \(i\), and any local anchored order on another \(M\)-vertex component with prefix size \(j\), there are exactly
\[
 \binom{i+j}{i}\binom{N-i+M-j}{N-i}
\]
ways to interleave the two prefixes and two suffixes respecting them. All comparisons across components factor through the anchor and are then automatically respected. Multiply and sum these integers to obtain the anchored prefix-size vector of the full order, and finally sum its entries. For an incomparable \(a,b\), add just the arc \(a\to b\) and recompute the number \(c\) of extensions respecting the augmented presentation. It remains acyclic and the arc simply enforces \(a\) before \(b\); the residual components can be recomputed directly, possibly merging two components. Test the exact inequalities \(Z\le 3c\le2Z\), where \(Z\) is the original extension count. All 799 cases pass.

The two replay files are `vi5_robust_types.py` (type catalogue, exact closure and stable-pair test) and `vi5_one_anchor_balance_replay.py` (reduced census and integer counts). No general Lean theorem is asserted here. The forest/very-good theorem is prior; the role of the bounded attached-size hypothesis is the exact finite reduction, not a claim about arbitrary cactus cover graphs or larger integrity splits. The census crosses the range of the separate through-order-14 enumerations; it does not depend on them.
