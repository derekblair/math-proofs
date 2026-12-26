# Lone inward branch cases at host49

At order26 let p have ten inward singleton leaves and one inward branch B, attached by its fixed root r_B→p. We certify all cases in which the branch has order 11,12,13,14 and the rest of the tree consists of the outward branches required to reach order26. This is not the whole n26 bridge.

## Regular extension lemma

Let T be regular on 2m+1 vertices. For p put S=N⁻(p), X=N⁺(p), both of size m. Suppose a rooted branch B of order ≤m has a nonroot leaf v for which B−v is m-unavoidable. If S has no source, each s∈S has an outgoing edge to X (its available outdegree there equals its indegree in S) and an incoming edge from X (its available indegree there equals its outdegree in S plus one). Embed B−v wholly in S, then extend the deleted leaf by a cross-edge of the required sign. The fixed root remains in S.

If every S has a source f(p), that source dominates p and all of S except itself; those m vertices exhaust its out-neighbors. Consequently N⁻(f(p))=N⁺(p) and
[
 N^-(f^2(p))=(N^-(p)\setminus\{f(p)\})\cup\{p\}.
]
Repeat the two-step move. The incoming set is the original S minus each successive selected source, plus the previous even-indexed centers. Every remaining original member dominates every inserted center: it lay in that center's incoming set when the center was inserted. Thus as long as an original vertex remains, a source must be one of the original vertices and dominates the rest. This successively peels S by sources and proves S is transitive, hence contains B (use a topological order of the oriented tree). For all applications here there are sufficient unused S vertices for p's inward singleton leaves and sufficient unused X vertices or a fixed outward reserve for p's remaining branches.

## Finite safe-hub lemma

Let T0 have 2m vertices, maximum indegree m, and no source. Its total deficit from m is m. Let L be all vertices with indegree ≤ℓ, where ℓ<m/2 (at most one such vertex), or m=24, ℓ=12 (at most two). There is a vertex p of indegree m that reaches every member of L in at most two directed steps.

If L is empty, choose any such p by the mean indegree m−1/2. For one low s let a=indegree(s)≥1. If any predecessor has indegree m, choose it. Otherwise its a predecessors each consume at least one additional unit of deficit, exhausting the remaining budget a. All these predecessors have indegree m−1, and all other vertices except s have indegree m. If no high can reach s in two steps, the a predecessors all dominate every high. Then their indegree is at most a−1 (they also dominate s), contradicting m−1>a−1. For two lows in the specified m=24 case, both must have indegree12 and all other vertices are high. Say s→t within the pair. Choose any predecessor p of s, necessarily high. It reaches s and reaches t by p→s→t.

For our choices m=22,23,24 and ℓ=m−12, the deficit bound ensures the required low multiplicity. A safe p of degree m splits T0−p into S=N⁻(p) of size m and X=N⁺(p) of size m−1. For any s∈L∩S a two-step path p→x→s supplies an incoming cross-edge with x∈X.

## Unified proof at branch orders 12,13,14

Let m be 22,23,24 respectively and r=25−m. At order26 the available outward patterns require r total seats: r=3 gives either three singleton leaves, or one singleton and a rooted order-two branch; r=2 gives two singleton leaves; r=1 gives one singleton. Any r out-neighbors permit the specified pattern, since an arbitrary two-set contains its directed edge and either designated root can be placed by choosing the embedding accordingly.

For b=12,13 the known guaranteed branch capacities are m+1=23,24. For b=14 the [immutable host25 atlas](https://github.com/derekblair/math-proofs/blob/aaccecc2db4912cc2c6ecd58e281b3ee28d2409b/research/sumner-order14-host25-complete/README.md) gives m+1=25 except pure in/out stars. The matching host49 pure-star proof (both orientations and arbitrary root positions) is in PURE-STAR.md. Hereafter b14 may be assumed nonpure. The integer identities b=m−10, |B−v|=m−11 and |B−{v,w}|=m−12 hold. The preceding verified branch guarantees give B−v universal at m and B−{v,w} universal at m−1 whenever v,w are distinct nonroot leaves.

If a vertex p has indegree at least m+1 and at least r out-neighbors, embed B wholly in its in-neighbor set and use the remaining ten required in-neighbors and r out-seats. Otherwise H={v: indegree(v)≥m+1} has each member of outdegree at most r−1. The number t of members obeys 2r−2≤t≤2r−1: the residual internal average is at most m, so 49−t≤2m+1; the internal arcs of H are at most t(r−1). The bound also holds for r=1 and t=0. If t=2r−2, then T0=T−H is regular of order 2m+1 and all edges point from T0 to H: each T0 vertex has total indegree≤m, while its average inside T0 already equals m. If t=2r−1, every H vertex exhausts its outdegree budget inside H, so again T0 dominates H. In this case T0 has even order 2m and indegrees ≤m. Choose r outward seats in H when enough are available.

For regular T0, use the regular extension lemma to embed B using an m-vertex S and at most one cross vertex in its out-set X (or entirely in transitive S). The ten singleton in-leaves fit in S afterward. If r≥2 then t=2r−2≥r and H houses all outward jobs, disjoint. If r=1 then H is empty, and choose an unused X vertex for the one out-leaf.

For even T0 suppose first that B has a nonroot outgoing leaf v. Take p of indegree m in T0 and embed B−v in S. Use one H vertex as the omitted leaf, as T0 dominates H. If r≥2, t=2r−1≥r+1, so reserve r distinct others in H for the outward jobs. If r=1, H is a sole sink already used for v; choose p's out-leaf from X instead. The ten p-in-leaves fit in unused S.

All other cases have every nonroot leaf a source leaf pointing to its branch parent. If T0 has a source a, its deficit exhausts the budget m, so T0−a is regular of order 2m−1. If B has at least two nonroot leaves, choose two v,w. Embed B−{v,w} in S=N⁻(p) within T0−a (size m−1). Assign v to a, and assign w to an incoming cross-neighbor of its parent in X=N⁺(p) within that regular tournament; every S vertex has one by the regular degree identity. There remain at least ten unused S vertices, and the H reserve supplies the r outgoing seats. If fewer than two nonroot leaves exist, B is a path (there are at least two leaves total, at most one allowed root); its known order-b unavoidability gives the direct wholly S argument with p of T0 indegree m.

Finally T0 may be source-free. Choose p as in the finite safe-hub lemma, with ℓ=m−12. Delete any nonroot source leaf v and place B−v within S. If its parent image s lies in L, it has an incoming cross-edge from X by the safe hub. Otherwise either it has such an edge or all its at least m−11 incoming neighbors lie inside S (p receives from s). The B−v embedding has only m−12 other vertices, so there is an unused incoming neighbor within S. Extend v there. At least ten S places remain for the independent p-in-leaves, and H houses the r outgoing seats. This proves the unified claim.

## Branch order 11

The exact small atlas CAP11 independently gives order11 universal at host21: all 108,968 unrooted oriented types with root-orbit sum 1,059,952. Directed-spine checks cover all but 61 unrooted types of weight 427; independent literal adaptive checks cover those with 424 median model comparisons (weighted widths 3,4,6: 100,317,10). In the original tree use p in a median order, splitting left and right into their exact 2N−1 widths. Its left jobs are B of order11, surplus 10, and ten inward singleton jobs, hence fit. The right side has one reserved singleton and three other vertices. Every possible rooted outward branch order is at most3, and an order3 type needs at most 4 seats; its surplus≤1 can be scheduled before the reserve. Order≤2 types have surplus zero. Thus the right queue also fits exactly.
