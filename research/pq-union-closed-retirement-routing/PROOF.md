# Exact single-resident retirement routing for union-closed schedules

## Scope

This note extends the [cycle-rank](../pq-retirement-dag-minor-lower/PROOF.md) and [triple-block](../pq-coupled-retirement-triples/PROOF.md) routes in draft #250. A block begins with all its slot capabilities. Its feasible **retired** subsets form a finite family `F` on a fixed finite set of slots `U`. Assume `∅,U∈F` and that `F` is closed under unions. The fully retired state has no seed and is omitted from the required routing cover graph. Here a cover means an inclusion cover between two feasible live retired sets; it is not required to retire only one slot. Required routes are single-source. An immutable DAG has one canonical vertex for the one resident seed of each feasible live state. An auxiliary vertex can carry any fixed capability subset, equivalently any fixed retired label, and distinct vertices may carry identical labels. Along each edge retired labels can only increase. Free edges form an undirected forest; every remaining edge charges one wrapped seed word. No multiple canonical resident seeds in one block, cross-block seed reuse, context-dependent aliases, multi-source edges, helper rewriting or record compression is counted in this model.

**Theorem.** If the full feasible live cover graph has `V` vertices and `E` edges, the exact minimum is `E−V+1` wrapped words, even with unrestricted auxiliary vertex labels, aliases, shared paths, and monotone shortcut edges.

For any auxiliary retired label `Z`, define its feasible interior as `I(Z)= ⋃{A∈F:A⊆Z}`. This is the greatest feasible set below `Z`, by finite union closure. Along a chosen monotone path for a cover `X⋖Y`, if `Z⊊Y` then `X⊆I(Z)⊆Z⊊Y`, so `I(Z)=X`. Once a label equals `Y`, every remaining label on the path also equals `Y`. Cut the path at its unique edge leaving the interior-X prefix and entering its interior-Y suffix. For each canonical state `A`, collect its vertex, all prefixes for outgoing covers, and all suffixes for incoming covers. This is a connected branch set about `A` in the underlying undirected graph. Every member has interior `A`, so branch sets do not intersect even when aliases and routes are shared. Each cover has a separate crossing edge, giving the full cover graph as a minor. The cycle rank of a finite undirected multigraph is monotone under taking minors, and deleting the charged edges leaves a forest. The live cover graph is connected because each live state has a chain of predecessors to `∅`, so its cycle rank is `E−V+1`.

For equality take the live cover graph itself. Choose one incoming free edge at every nonroot vertex and wrap all other incoming edges. All chosen parents lead back to the root along strictly decreasing retired subsets, so they form an undirected spanning tree. Every legal monotone advance can follow a cover path. The last retirement erases the seed and needs no destination edge. This is the same typed derivation and scoped wrapping model as the previous work, not a cryptographic entropy bound. If disjoint blocks are handled independently, their exact costs add; a hypothetical shared canonical seed authorizing multiple blocks is outside the claim. Even for a shared auxiliary with one fixed capability label, live routes from two disjoint block universes cannot meet there: the common allowable capability subset would be empty, hence unable to authorize either live destination.

**Dual variant.** The same exact lower bound and construction apply when the feasible retired sets are instead intersection-closed (and still include the least and greatest set). Use the least feasible superset `J(Z)=∩{A∈F:Z⊆A}`. For a route from `X` to a cover `Y`, labels equal to `X` give a pure source prefix; every other route label has `J(Z)=Y` and belongs to the target suffix. Contract the resulting branch sets as before. This does not require the independent-history model and does not assert arbitrary intersection-closed schedules are induced by that model.

**Why some closure hypothesis matters.** In an unrestricted coupled schedule take live states `∅`, `X_i={a_i}` for `1≤i≤k`, and `Y_j={a_1,…,a_k,b_j}` for `1≤j≤ell`. Use `k≥2` and `ell≥2` and add an always-live dummy label if necessary to keep every displayed set live. The cover graph has rank `(k−1)ell`. In a nonclosed family the set `Z={a_1,…,a_k}` can be infeasible yet allowed as an auxiliary. The routing graph with edges `∅→X_i→Z→Y_j` (each distinct edge once) has rank `k−1` and monotone labels. Choosing one incoming free edge per nonroot yields `k−1` wraps. Thus the full Hasse-graph minor need not persist without a union-closure or equivalent prefix assignment hypothesis.

## Exact lattice counting without enumerating 32^g counter vectors

In the frozen #250 fixture each object `i` has a fixed coordinate support `S_i` in a block and an independently advancing retirement count `d_i∈{0,…,r}`. The projected progress has `x_a=max_{i:a∈S_i} d_i`, with empty maximum zero. The level sets `T_j={a:x_a≥j}` form a decreasing multichain of length `r` in the union closure `L` of the projected supports. Conversely any such multichain is realized by taking `d_i` equal to the largest level containing its whole support (or zero; ignore empty supports). Indeed each `T_j` is the union of supports it contains. The family of actual retired sets is union-closed: taking coordinatewise maxima of two histories realizes the union. From any current history inducing `x`, any larger feasible `y` can be reached monotonically by advancing each object count to the maximal history compatible with `y`.

A cover in the multichain order changes exactly one level. If different levels change, replacing just the first changed level by its larger value gives a valid intermediate chain. If exactly one changes from `X` to `Y`, any intermediate set in `L` between `X,Y` fits between the same two neighboring levels, so this is a cover exactly when `X⋖Y` in `L`. Let `A_j(Y)` count length-`j` multichain prefixes whose sets are all supersets of `Y`, and `B_j(X)` count length-`j` suffixes whose sets are all subsets of `X`. Start both at one for the empty chain; summing over one feasible superset/subset at each step gives the recurrence. Then
```
V = A_r(∅) − 1
E = Σ_{j=1}^r Σ_{X⋖Y in L} A_{j−1}(Y) B_{r−j}(X) − indegree_L(top).
```
The final term omits edges to the all-dead chain: only its last level can change in its predecessor. Subset and superset zeta transforms compute all chain counts using Boolean masks, in `O(r(g·2^g+|H(L)|))` after generating the one-level cover graph. Exact subset-partition DP fixes the lowest remaining coordinate in one chosen block; the remaining blocks are an independent instance, so it checks every partition.

## Matched synthetic fixture

Take the 512 largest weight-six 12-bit masks, in decreasing numeric order. For each nonempty block, intersect these masks with its coordinate bits. Use 31 bank retirements per coordinate, i.e. 32 possible progress counts including zero. The 12 coordinates are not 12 real tenants. Charge one 32-byte resident seed per nonempty block at full availability and one 32-byte word per wrapped edge. The exact partition optimum is:

| Blocks | Protected seed bytes | Wrapped words | Extra public routing bytes |
|--:|--:|--:|--:|
|1|32|13,829,212,797,798|442,534,809,529,536|
|2|64|6,079,211,528|194,534,768,896|
|3|96|6,799,066|217,570,112|
|4|128|208,684|6,677,888|
|5|160|86,638|2,772,416|
|6|192|5,760|184,320|
|7|224|4,800|153,600|
|8|256|3,840|122,880|
|9|288|2,880|92,160|
|10|320|1,920|61,440|
|11|352|960|30,720|
|12|384|0|0|

For example the three-block optimizer is `{0,5,6,7},{1,2,3,4},{8,9,10,11}`, and the two-block optimizer is `{0,7,8,9,10,11},{1,2,3,4,5,6}`. The four- through six-block entries reproduce the earlier optimum restricted to triples, now without any maximum block size. The small secret-state points are mathematically exact but impractical given their public capacity cost. Neither the 832,096-byte setup/table baseline nor persistent metadata, commitment/signatures, rollback anchor, transient work, cold fetch or availability guarantees are in the extra-routing column. Compile `count.cc` and `cold_high.cc` with C++17. Run `./count > count.out; python3 verify.py; ./cold_high` for the independent replay. Compile and run `cold_high.cc` in the same working directory for an independent inclusion-and-recurrence check of all 1,586 higher-dimensional blocks.

The optimization is purely on the retirement wrapper, not on the underlying [NIST ML-KEM standard](https://csrc.nist.gov/pubs/fips/203/final). Conditional security stays within the predecessor's threat model: authenticated clean setup, genuine erasure, atomically advanced nonrollback admission, independent tagged derivations, authenticated immutable route data, and no transcript authorization of raw seeds. Old snapshots retain their then-live authority. Agent choices remain subject to the same capability and API boundaries; compromising the trusted endpoint, substituting authorization, or giving raw transient memory access is outside the model. There is no new KEM, implementation, measured resilience, deployment recommendation, unrestricted lower bound, or claim of superiority over RSA, ECC, or ML-KEM. Compare [Crampton et al. on tree-partition key assignment](https://arxiv.org/abs/1608.08386) and [Backendal, Günther, and Paterson on puncturable key wrapping](https://eprint.iacr.org/2022/1209); priority for the narrowly stated union-closed routing theorem is not established.
