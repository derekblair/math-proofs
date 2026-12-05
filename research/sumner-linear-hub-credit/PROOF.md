# Linear tournament bounds for signed hub forests and directed tails

This is a written structural proof, not a Lean result or a claim that the theorem has publication priority. It uses the classical asymptotic Sumner theorem only on smaller components, not a claimed new finite order-16 result.

## Torso credit lemma

Delete the marked hub p from an oriented tree; its components are inward or outward according to their attachment arcs. Suppose the inward and outward forests can be packed into any tournaments of orders I and O, respectively, with I at least one. Choose a torso made of the hub, all outward components, and optionally some inward components. Suppose every tournament of order C contains a torso copy in which at least q chosen nonhub images are out-neighbors of the hub image, whether required by torso edges or not. Put w equal to the torso order minus one and let I0 be a packing cap on the omitted inward forest. Then the whole tree occurs in every tournament of order at least

```
max(2I+C−1, O+w−q+I0).
```

If some host vertex has I predecessors and O successors, pack the two forests on their respective sides of it. Otherwise every vertex with at least O successors has indegree at most I−1. Their number is at most 2I−1, by averaging the indegrees of their subtournament. Embed the certified torso into their complement, which has at least C vertices. Every vertex in that complement has host indegree at least N−O. Only w−q of its chosen nonhub vertices can block hub predecessors. Hence there are enough unused predecessors for the remaining inward forest. All omitted edges are within that forest or its prescribed attachment arcs, so no further condition is needed.

Each component on s vertices known universal at c≥s may be packed in sequence if c vertices remain when it is to be placed. Order by decreasing slack c−s; swapping an adjacent inversion weakly decreases the maximum of required load plus preceding size. Thus the exact threshold in this sequential seat model for a forest on D vertices is D plus the maximum of zero and (slack minus later volume) over its jobs. This is exact for the seat model, not necessarily the true unavoidability number of the forest. In fact, a sole pure star on s≥3 vertices plus s−3 singletons cannot be packed in exactly 2s−3 seats: a regular tournament of that order avoids the star. One more singleton does give enough seats via the 2s−2 bound for pure stars. Likewise, the cut guarantee N−2I+1 cannot be strengthened from the outdegree dichotomy alone: let a regular set of 2I−1 vertices dominate a set of size L, all of whose outdegrees are below O≤L.

## Balanced, arbitrary-sign, logarithmic-degree family

The [Kühn–Mycroft–Osthus theorem](https://arxiv.org/abs/1010.4430) says there exists a cutoff m0 such that all order-m oriented trees are (2m−2)-unavoidable for m≥m0. The proof here does not assert a numerical value for m0.

Suppose the total incoming and outgoing component sizes of a hub are D and b, with b≥m0, and that the incoming components pack in exactly D seats by the sequential condition above. If a is the number of outward children and D≥b−a−1, then the complete tree on n=D+b+1 appears in every tournament on 2n−3 vertices. Indeed, join the outgoing forest arbitrarily to a single tree, giving O=2b−2 by KMO. The torso on b+1 gives C=2b, and q≥a by the prescribed arcs. Substitute I=I0=D and w=b. No limitation on the internal signs is used.

For an explicit infinite balanced sequence with no hub singleton at all, start the incoming forest with a directed path on h≥m0 vertices. Its cap is h by the Hamilton path theorem. At every step prepend an arbitrary rooted oriented tree of size two more than the existing incoming volume. Its cap slack equals that existing volume, so exact packing persists. Once the volume is D, choose a **single completely arbitrary** outward rooted oriented branch of size b=D. All certificates apply. The hub degree is logarithmic in n, while one arbitrary inward branch has roughly n/4 vertices and the arbitrary outward branch has roughly n/2. This is not a fixed-deficit, high-degree or all-leaves-at-one-hub theorem.

## Directed tails: a direct median-order argument

Suppose the only outward branch of p is a directed path on b vertices, attached by an arc from p to its first vertex. For every inward forest with packing cap I, the full T is universal at N=2I+b. In a median order of N host vertices, put p at position 2I. Its 2I−1 predecessors in the order contain at least I vertices pointing to p: moving p before them could otherwise improve the score. Pack the inward forest there. Adjacent arcs in the median order all point forward, so the suffix from p through the final b vertices is the prescribed outward path. There is no constraint on b other than positivity. This argument is stronger than naively applying the torso lemma to this specialization.

For k arbitrary inward m-vertex signed components with m≥m0, one can take I=(k+1)m−2 by KMO. For any b, the order is n=km+b+1 and the host bound is 2(k+1)m−4+b. Whenever b is a prescribed positive linear multiple of m, both the core and outward side occupy positive linear fractions, and the resulting ratio is strictly below 2 provided b>2m−6. The exact known broom lower bound discussed below is recovered when incoming jobs are all singleton. For general in-arborescences the correct lower bound uses the unavoidability of their entire inward torso, not just hub indegree.

## A branched outgoing torso with optimal root credit

Take p with **two** outward attachments: one to the first vertex of a directed path on b−1 vertices, the other to an additional singleton. Assume b≥3. The outward forest packs at O=b (a Hamilton directed path on b vertices supplies a b−1-path plus one unused vertex). We claim the torso is universal at C=b+1 with root credit q≥ceil(b/2), despite p not being preselected in the host.

In a (b+1)-tournament G choose a maximum-outdegree p. There is an out-neighbor v such that p reaches every other vertex in G−v. To prove this, suppose deleting one out-neighbor v leaves a nonempty unreachable set X, and let A be the set reachable from p after the deletion, including p. Every x in X dominates all of A; any opposite edge would give reachability. The outdegree of p in G is at most |A|, counting v. If X had at least two vertices, an x in X with an outgoing edge to another member would have strictly more than |A| successors, contradicting maximality. Thus X={x}. It follows that d⁺(p)=|A|, p dominates all other A vertices and v, and x is the unique predecessor of p. Also x already dominates A, so it cannot dominate v by maximality; hence v is the unique predecessor of x. The same argument for any bad deletion would have to use the same x and the same v. At most one deletion is bad, and p has at least two successors since b≥3.

In G−v take a longest directed path starting at p. If any vertex y outside this path receives an arc from it, either y can append to the path or it can be inserted between two consecutive vertices where the direction changes from pointing to y to receiving from y. Thus a nonspanning longest path would send no edge outside and contradict reachability. Its spanning path starting at p and the omitted v yield the required torso. Because all b+1 vertices were used, its credit is the outdegree of p, at least ceil(b/2). For even b no greater q works in a regular host. The b=2 exception is genuine: a directed triangle does not contain a spanning out-star.

With no inward components in the torso, the claimed upper bound from the dichotomy is now

```
N = max(2I+b, I+b+floor(b/2)).
```

Take k≥1 arbitrary inward-rooted components on m≥m0 vertices apiece and b=2[(k+1)m−2]. Equal KMO caps give I=(k+1)m−2. Consequently n=(3k+2)m−3 and N=4(k+1)m−8. The hub has k+2 neighbors, including its two outgoing attachments, but the internal degrees of the arbitrary inward components are unrestricted. For k=1 the ratio tends to 8/5 with a completely arbitrary oriented m-tree occupying one fifth of the tree; for k=2 to 3/2; for k=3 to 16/11. The ratio approaches 4/3 as the chosen fixed k increases. These bounds apply at the same ratios as a directed tail but with a truly different outward forest and a guaranteed branching hub leaf. The unbranched median-order argument does not simply deliver the extra outward leaf.

An explicit all-size variant replaces KMO by the classical (3m−3)-unavoidability theorem of El Sahili for m≥2. This theorem is stated as Theorem 1.3 of [the exact KMO paper](https://web.mat.bham.ac.uk/D.Osthus/exacttrees3.pdf). Then I=(k+2)m−3 and choosing b=2I gives N=4(k+2)m−12 and n=(3k+4)m−5. Neither bound is asserted to be the exact unavoidability number, and no publication-priority claim is made for either new estimate.

When the outgoing torso instead has another certificate C≤2b−2δ and I=I0=D+δ for the inward forest, set O=C (delete the torso hub to obtain an outgoing forest copy) and q=a, w=b. The target N=2n−3 follows whenever D≥b−a+1−δ. Thus torso savings pay for twice the inward sequential packing waste even if exact inward packing fails. The explicit [Dross–Havet leaf bound](https://arxiv.org/abs/1812.05167), for example, supplies C≤ceil(3(b+1)/2+3ℓ/2−2) for ℓ torso leaves; this applies to internally mixed orientations as well.

## An exact threshold transfer and its boundary

For an out-arborescence S on b+1 vertices rooted at p, let a be the number of its root children. Add D incoming singleton leaves at p to obtain T. Write C=u(S) and let O be any outward-forest packing cap. If D≥1 and D≥b−a+1−(C−O), then

```
u(T) = 2D−1 + u(S).
```

The torso lemma gives the upper bound with q=a. In particular one may choose O=C and require only D≥b−a+1. For the reverse bound, let a regular (2D−1)-tournament A dominate a (C−1)-tournament L omitting S, which exists by minimality of C. The image of p cannot lie in A, because it would have only D−1 predecessors. If p lies in L then every vertex reachable from p by a directed path in the target must lie in L, since L sends no edges into A. In an out-arborescence this includes every S vertex, contradiction. If an improved torso certificate has guaranteed credit q>a, the same proof permits the weaker balance D≥b−q+1−(C−O).

The out-directed reachability hypothesis in this lower proof is essential: take the signed torso p→r←x and let A (regular of order 2D−1, D≥2) dominate a directed 3-cycle L. The cycle omits S, but this constructed host contains T: put p→r on a cycle arc, choose x in A, and choose D other members of A as the p-leaves. Thus one cannot use the same obstruction for arbitrary mixed torsos. In a general signed torso only the p-out-reachable subtree is forced to stay in L.

For an outward directed path, the exact value is 2D+b for all positive D,b without a balance condition: in a median order on 2D+b host vertices, place p at position 2D. At least D earlier vertices point to p by median feedback and p plus the final b vertices is a directed path of the required size. The lower construction for this broom already appears explicitly in [the KMO approximate Sumner paper](https://arxiv.org/abs/1010.4429), so it is a prior-art control, not a novelty claim. The wider exact threshold transfer likewise still needs a priority comparison.

More generally, let T be the union of an in-arborescence S_in and an out-arborescence S_out identified at their roots. The same dominance-cut argument gives u(T)≥u(S_in)+u(S_out)−1: let an avoiding tournament of size u(S_in)−1 dominate one of size u(S_out)−1. If p lies in the first, all of S_in stays there by directed reachability toward p; if it lies in the second, all of S_out stays there. Both are impossible. Taking S_out to be a directed path on b+1 vertices gives the lower bound u(T)≥u(S_in)+b. It is **not** enough to assume a regular (2D−1)-vertex first block when the D-vertex inward forest has nonsingletons: paths force their images into that block but do not require them all to be immediate hub predecessors. This is a lower bound; the exact transfer theorem above supplies an upper bound in its stated singleton regime.
