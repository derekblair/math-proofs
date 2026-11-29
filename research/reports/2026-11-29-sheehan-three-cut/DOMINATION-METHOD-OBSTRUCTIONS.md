# Domination witnesses do not always exist, even with a visible second cycle

The 4-regular Sheehan conjecture is unchanged. We give explicit obstructions to the red/green domination **proof strategy**, not to the existence of a second Hamilton cycle.

Fix a red Hamilton cycle in a 4-regular simple graph and call all remaining edges green. A set is red-stable if it contains no red edge. It is strongly green-dominating if every outside vertex has a green neighbor in it, and weakly green-dominating if this is required only for every red neighbor of the set. The weak form with a nonempty set already suffices for a second cycle by Thomassen; see [Jooken–Zamfirescu, Lemma 14](https://arxiv.org/abs/2606.02279). The recent [Liu–Liu–Ning theorem](https://arxiv.org/abs/2611.06985) uses strong domination to obtain a second Hamilton cycle for all regular degrees at least 17, with its new even-degree result starting at 18.

## 1. Even the weak condition can fail indefinitely

For any positive integer $m$, use $m$ cyclically indexed blocks of five distinct vertices. Red visits each block as $0,1,2,3,4$, then joins $4_i$ to $0_{i+1}$. Green visits the same blocks as $0,2,4,1,3$, then joins $3_i$ to $0_{i+1}$. Both factors are edge-disjoint Hamilton cycles. Thus their union is 4-regular and 4-edge-connected, and the second cycle is already displayed.

There is no nonempty red-stable weakly green-dominating set. Say a bit is true if its block vertex is selected:
1. If $2_i$ is true, red stability excludes $1_i,3_i$. Weak domination of $1_i$ forces $4_i$. Weak domination of $3_i$ then forces $0_{i+1}$, a red conflict.
2. If $0_i$ is true, red stability excludes $1_i$; we already excluded every 2. Weak domination of $1_i$ forces 4 or 3 in its block. In the 3 case, weak domination of $4_i$ would require an absent 2 or 1. In the 4 case, weak domination of $3_i$ forces $0_{i+1}$, again a red conflict. Hence all 0s are false.
3. If $3_i$ is true then red excludes $4_i$. Weak domination of $4_i$ forces $1_i$. Weak domination of $2_i$ then demands an absent 0 or 4. So all 3s are false.
4. If $1_i$ is true, weak domination of $0_i$ would require an absent 2 or an absent previous 3. If $4_i$ is true, weak domination of $3_i$ would require an absent 1 or a next 0. Both are impossible.

Lean verifies the exact five weak implications and the arbitrary successor-permutation block proof. The formalization does not identify this pointwise system with an entire abstract Hamilton-cycle theorem. The example is a failure of a sufficient condition **despite** the presence of two Hamilton cycles.

## 2. Strong domination can fail in every possible order except six

In the same block scheme, for strong domination the green successor permutation may differ from the red successor. Each old block's vertex 4 is forced: if 4 is absent and 2 present, red forbids 1 and 3 and green 1 is uncovered; if both 4 and 2 are absent, green vertices 2 and 4 force 0 and 1, a red conflict.

This also yields padding to every order $n\ge20$. Start with $m=\lfloor n/5\rfloor$ same-successor blocks. Keep seams $m-1,0$ unchanged in both cycles and all internal block edges unchanged. Put up to four new vertices in seams 1 and 2:
- One: red adds it on seam 1, green on seam 2.
- Two: each factor uses one new vertex on each seam, in opposite assignments.
- Three $a,b,c$: red seam 1 uses $a,b$, seam 2 uses $c$; green seam 1 uses $c,a$, seam 2 uses $b$.
- Four $a,b,c,d$: red seam 1 uses $a,b,c,d$; green seam 2 uses $c,a,d,b$.

The new red and green links are disjoint in each case. The only original endpoints that the two factors can share at a common seam are the first 0 in the following block, with different final fresh vertices in these cases. Now all old 4s remain forced by internal neighborhoods. Red seams 0 and $m-1$ exclude 0 in blocks 1 and 0, respectively. In distinguished block 0, red excludes 3; strong green domination of 3 then forces 1 and hence excludes 2. The previous block's 3 is also absent. Green vertex 0 in block 0 is uncovered.

For $5\le n<20$, the replay checks explicit obstructions at every order except six, each with both red and green Hamilton factors. At $n=6$, the complement of red is two triangles connected by a perfect matching; deleting a perfect matching leaves just four possible green 2-factors, which the replay checks all admit a strong witness. No simple 4-regular graph exists below order 5.

## 3. Even-order, 4-edge-connected examples with odd green factors

For any even $m\ge6$, keep red's cyclic block order. Give green a successor permutation with one cycle on block indices $\{0,2,4\}$ and the other on the remaining $m-3$ indices. This yields exactly two odd green cycles of lengths 15 and $5(m-3)$. The preceding forced-4 argument does not depend on green using red's successor and still blocks strong domination. In detail all old 0s (by red predecessor 4) and all 3s are absent. Each green 3 then demands its own 1 and so no 2; every green 0 is then uncovered. An independent second Hamilton cycle is explicitly obtained by changing a single red block traversal to $0,2,1,3,4$ using two green edges.

The graph is 4-edge-connected. A nontrivial cut in a 4-regular graph has even size and crosses the red Hamilton cycle at least twice. A cut of size two would therefore be a proper single red cyclic interval with all green components wholly inside or wholly outside. But any nonempty proper union of these two green components is a scattered set of whole red blocks, not a red interval.

There is also a smaller even-order obstruction with odd green components, at order 22, tested explicitly. Its red cycle is
$0,1,2,3,4,5,12,13,14,15,16,6,7,8,9,10,11,17,18,19,20,21$;
green cycles are
$(8,0,3,6),(1,10,4,7),(9,2,11,5),(12,18,20,16,17),(15,19,14,21,13)$.
All 16 ways to choose three stable vertices in each of the two consecutive six-vertex red paths fail to give two selected vertices in each of their three green four-cycles, which proves strong impossibility. An additional literal full test rules out weak sets on this instance only. The replay checks all red intervals for 4-edge-connectivity and gives a valid second Hamilton cycle. It also verifies a common-edge subdivision extension that preserves the strong obstruction and explicit second cycle for every even order from 22.

The accompanying replays are exact, and the Lean proof is about the stated logical obstructions. These do not refute the existence of another cycle in any graph, and the general Sheehan target remains open. Indexed novelty searches and live primary literature were used; direct Google results were not inspectable and there is no firstness claim.

## 4. A smaller local obstruction and all even orders with odd factors

There is a compact strong-domination obstruction on red path $0,1,\ldots,7$ and a green path on the same vertices in order $0,2,4,1,6,3,5,7$. The six internal green closed neighborhoods cannot all be met by any red-stable set, regardless of what edges the endpoints acquire outside these paths. Lean verifies all 256 local masks exactly. The reference census also checks every smaller edge-disjoint red/green path pair (up to seven vertices) has a feasible set for its analogous internal requirements.

For any even $n\ge14$, extend this eight-vertex gadget to a green 9-cycle by appending one vertex $a$, and take the other $m=n-9$ vertices $b_0,\ldots,b_{m-1}$ as one green cycle in step-2 order modulo the odd $m\ge5$. Red appends $b_0,a,b_1,\ldots,b_{m-1}$ after the gadget path and then returns to 0. The two green components interleave in red, so there is no green-closed red interval and the graph is 4-edge-connected. The gadget's strong obstruction is unchanged. Swapping red visits 3 and 4 replaces red edges $23,45$ by green edges $24,35$ and gives a second Hamilton cycle. Exact supplementary fixtures give the same properties at even orders 8, 10 and 12, so there are such graphs at every even order at least 8, **with exactly two odd green cycles**. This does not assert weak failure throughout that entire odd-factor family.

The same eight-path gadget extends to both colors Hamilton for all $n\ge12$: close the paths through $d=n-8$ fresh vertices, red in natural order. For even $d\ge4$ green uses fresh odd indices ascending then even indices ascending; for odd $d\ge5$ it uses odd indices ascending followed by $0,4,6,\ldots,d-1,2$. Their first and last fresh vertices differ from red's respective endpoints, and no consecutive green fresh indices have difference 1. Thus the paths remain edge-disjoint. Use explicit finite fixtures below 12; this is another proof of the all-orders strong claim.
