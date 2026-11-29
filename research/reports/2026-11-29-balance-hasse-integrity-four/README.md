# The one-third/two-thirds conjecture at Hasse vertex integrity four

**Restricted theorem.** Every finite nonchain poset whose undirected Hasse graph has vertex integrity at most four has two elements $x,y$ such that the fraction of linear extensions placing $x$ before $y$ lies in $[1/3,2/3]$.

This is an analytic plus finite exact proof of the restriction, not a solution of the unrestricted conjecture. Two finite tests at large order are implemented in Lean; this does not formalize the structural reduction, the measure argument or the entire restricted theorem.

## 1. General reductions

Write $(s,b)$ for a set of $s$ named anchors such that all components of the remaining cover graph have at most $b$ vertices and $s+b\le4$. With empty residual set, the poset has at most four vertices. If $s=0$, a balanced pair in one component retains its probability under disjoint interleaving: every tuple of component linear extensions admits the same multinomial number of interleavings. A nonchain component of order at most four is balanced, e.g. by the [reported exhaustive result through order 14](https://arxiv.org/abs/2607.23926); if all components are chains, the cover graph is a forest, covered by [Zaguia's theorem](https://arxiv.org/abs/1610.00809).

Two distinct residual components isomorphic as directed cover graphs with named anchor incidences can be swapped by an automorphism. No other residual component has an arc to either one, and the swap fixes the anchors. A vertex and its counterpart have order probability exactly one half by this involution. We may therefore assume no repeated attached type.

## 2. One anchor, residual order at most three

The [one-anchor argument](BALANCE4-ONE-ANCHOR.md) is analytic. A nonforest instance has a four-cycle through the anchor. Twins or the component swap handle all but a unique diamond with the anchor in the middle. Zaguia's very-good-pair criterion or a component exchange eliminates all attachments except at most one incoming fork and its dual. The remaining four rooted configurations have either a reversing symmetry or a very good pair.

## 3. Two anchors, residual order at most two

A two-vertex residual component is an oriented cover $a<b$. Each anchor is incident to at most one of its endpoints. If both arcs point into or both point out of the anchor, one of the two anchor arcs is transitive via $a<b$. If they point opposite ways, they create a cycle or make $a<b$ transitive. A singleton offers three possibilities relative to each anchor, and a two-vertex edge five independently (none, either direction to either endpoint). This yields $3^2+5^2=34$ candidate types even before testing whether their displayed arcs really are covers. The anchor-to-anchor cover is either absent or oriented one way after relabeling. Distinguish among anchors joined by a cover, comparable without a cover, and incomparable.

### A stochastic shortcut

Sample independent uniform coordinates on $[0,1]$, conditioned on the strict inequality for every oriented cover. Their rank order is a uniform linear extension: every order cone has the same measure. Conditional on the two anchor times in a feasible order, distinct components have independent coordinate laws. Cross-component comparabilities implied by paths through anchors impose no additional constraint after the cover inequalities hold.

A singleton is uniform on its interval. For a two-vertex component $X<Y$, with direct anchor inequalities giving $X\in[L_X,U_X]$, $Y\in[L_Y,U_Y]$, the support of $X$ is $[a,b]=[L_X,\min(U_X,U_Y)]$ and its density there is proportional to
$$f(t)=U_Y-\max(t,L_Y).$$
Feasibility requires a nondegenerate support for both variables. The density is nonincreasing, so its law is stochastically at most uniform on the support. It is stochastically at least the scaled Beta$(1,2)$ law: $f(t)/(b-t)$ is nondecreasing for $a\le t<b$. On the constant segment this is immediate, and on the decreasing segment the derivative is $(U_Y-b)/(b-t)^2\ge0$. If two normalized densities have a nondecreasing ratio, their difference changes sign at most once, from nonpositive to nonnegative. Integration of the difference from the left endpoint gives the first-order stochastic ordering. The upper endpoint law follows by reflection. A singleton is allowed in either orientation sandwich.

Suppose two fixed vertices in distinct components have the same effective interval and compatible orientations (both lower endpoints, both upper endpoints, or at least one singleton) **for every feasible anchor order**. For each feasible anchor coordinate pair, their independent laws lie between the same extremes. Using independent inverse-CDF uniforms for the two variables bounds their comparison probability by the comparisons between the two opposite extreme laws. For uniform $U$ and Beta$(1,2)$ variable $B$ on $[0,1]$, independent, $\Pr(U<B)=\mathbb E[B]=1/3$ and $\Pr(B<U)=2/3$. Reflection swaps the extremes. The fixed pair is thus balanced conditionally and unconditionally.

### Exact residual cases

When the anchors are comparable, the two times and the endpoints 0 and 1 give only six possible nondegenerate intervals. Unless a stochastic-match pair already exists, each interval can support at most one lower-type and one upper-type endpoint, or one singleton that excludes both. Repeated endpoints of the same kind would necessarily belong to distinct components. Thus at most twelve residual vertices remain and the total order is at most fourteen. This argument does not depend on whether the anchor comparison is a cover.

Enumerate subsets of the 34 types under the three actual anchor relation cases. For each order, record the interval endpoints by anchor ranks, truncating the support of $X$ at $U_Y$ and the support of $Y$ at $L_X$. A type with infeasible local supports in a required anchor order cannot occur. A single-type or pair-type subgraph whose given arc already has an alternative path, or that contains a directed cycle, cannot occur in any full Hasse graph because those witnesses survive adding vertices. Prune these failures and the explicit stochastic-match pairs. At leaves, **recheck** the full transitive closure and exact anchor relation instead of assuming pairwise compatibility implies global compatibility.

| Anchor relation | Single types retained | Subsets visited | Valid residual subsets | Maximum order |
|---|---:|---:|---:|---:|
| Incomparable | 26 | 8,446 | 8,446 | 16 |
| Comparable, no cover | 30 | 3,441 | 1,479 | 14 |
| Joined by a cover | 17 | 546 | 546 | 12 |

The [exact replay](balance4-two-anchor-replay.py) verifies all 10,471 valid rows directly by integer ideal DP. A transition adds a currently minimal unused vertex; forward and backward counts multiply to count complete extensions through it. The count for $x<y$ sums the transitions adding $x$ while $y$ is absent, counting each qualifying extension once. There are eight survivors above order fourteen, all with incomparable anchors. In all eight, the anchor pair itself is balanced. The published order-fourteen census can alternatively replace the smaller leaf checks. The Lean file Integrity4TwoAnchorHighFull.lean independently regenerates the eight large incomparable cases from a conservative local filter without requiring Hasse-transitivity pruning, computes both anchor orientations by exact gap convolution, and checks each anchor pair. It also checks that no comparable-anchor candidate is large. Its four theorems use kernel reduction; their axiom reports contain only propext.

## 4. Three anchors, singleton residual components

For each singleton $z$ record its sets of strict predecessors and successors among the anchors. These are an ideal and a filter in the anchor order, disjoint, with every member of the first strictly below every member of the second. A comparison between distinct outside vertices must be witnessed by a cover path through an anchor, so no further information is needed. Duplicate signatures induce a swap: equal anchor relations imply equal outside relations by the same path argument, and any comparison between the two would put an anchor in both of their common signature sets.

There are five anchor orders up to relabeling, with 15, 12, 12, 12 and 10 possible signatures: antichain, one comparable pair, V, dual V, and chain. For each anchor linear extension place each singleton in any gap respecting its signature. A gap with $r$ singletons contributes $r!$ arrangements: required outside comparisons go through an anchor and cannot occur in a common allowed gap. Count a specified pair by summing the relevant assignments over anchor orders. Two singletons sharing a gap have either relative order equally often.

The [direct gap replay](balance4-three-anchor-replay.py) covers all 46,080 signature subsets. All 46,064 nonchains contain a balanced pair and 16 chains are excluded. For the 579 subsets above order fourteen, a separate Lean computation finds a balanced anchor pair except in the one-comparable-pair anchor form with full signature support. In that case, the first anchor and the singleton of empty signature have count $6{,}435{,}072$ out of $9{,}807{,}840$ in the indicated order. The published order-fourteen census can alternatively handle the smaller subsets.

## 5. Evidence and scope

The structural reductions, the one-anchor proof, and the conditional density argument are written math. The two-anchor Lean certificate checks its finite arithmetic by kernel reduction; the three-anchor certificate uses compiler evaluation (native_decide), not kernel-only reduction. The Python replays use only exact integer arithmetic for the checks. Neither establishes an end-to-end formalization of this restriction. The [general conjecture remains open](https://arxiv.org/abs/2609.30888). A literature recheck found the forest theorem, the finite order bound, and the recent general improvement, but no identical result for integrity four. Direct Google results were unavailable here. No priority claim.
