# A rank-compressed bound for two signed leaf wings

Let an oriented tree T have n vertices and a core H of k≥1 vertices obtained by deleting its original leaves (assume n≥3). Each of the other vertices is therefore a leaf at a core vertex. Let I,O be the total numbers of leaves directed toward and away from their core parents, respectively. Write s₋,s₊ for the numbers of core parents carrying at least one leaf of the respective sign. An anchor with both signs contributes *once to each count*. Write L=I+O=n−k. Suppose every h-vertex tournament contains the particular oriented core H, with h≥k.

**Rank-compressed wing theorem.** Define e₋=h−s₋−1 when s₋>0, and e₋=0 when s₋=0, with e₊ defined similarly. Then T embeds in every tournament of order

    N = h + 2L + e₋ + e₊.

Thus the Sumner target 2n−2 is sufficient in the mixed-sign case whenever s₋+s₊≥3h−2k. In the one-sign case it is sufficient whenever the number of occupied parents s satisfies s≥2h−2k+1. All statements hold for larger host orders by restriction.

### Proof

Take a maximum-forward vertex order of the host. Every consecutive interval inherits this property, since its reordering does not change the total forward arcs joining it to the outside. Moving an interval endpoint to the opposite end shows that its relevant in- or outdegree inside the interval is at least half the other vertices, rounded up.

Reserve a middle interval of h positions, with W₋=2I+e₋ before it and W₊=2O+e₊ after it. These lengths are nonnegative: an empty side has width 0, and a nonempty side has at least one leaf and e≥−1 because s≤k≤h. Pick any copy of H in the middle. For an incoming anchor at position i, with i counted from 0, put o=i and δ=2c−o, where c counts earlier in-neighbors **inside the middle**. For an outgoing anchor take o=h−1−i and c the later out-neighbors inside the middle. Median feedback and c≤o give 0≤δ≤o; in the corresponding exterior wing of width W, feedback gives at least

    floor((W+o+1)/2)−c = floor((W+1−δ)/2)

compatible seats. This bound already excludes every middle vertex, whether used or unused.

For a side with s>0 positive bundles, the s offsets o are distinct elements of {0,…,h−1}. In ascending order they satisfy o_j≤h−s+j (0≤j<s): otherwise there would not be room for the s−1−j larger offsets. Sorting the credits independently cannot make their order statistics larger than those of the offsets: for every threshold u all offsets≤u had their own credits≤u. Thus `δ_j≤h−s+j`. Put positive bundles in **descending credit order**, breaking ties arbitrarily but fixing the same reversed tie order for ascending ranks. For the bundle of rank j, the j later bundles contain at least j leaves in total, so the number of seats needed cumulatively through this job is at most B−j, where B is the total leaf count on the side. Its guaranteed pool contains at least B−j: the required inequality is

    e ≥ δ_j−1−2j,

and the right side is ≤h−s−j−1≤h−s−1=e. Greedy assignment therefore always succeeds. The other wing is disjoint; in particular using the *same parent* for both signs creates no seat conflict. Adding the reserved lengths gives the asserted host size.

This proof never enumerates an oriented tree or a tournament. A more general placement variant is useful: if one can choose a core injection whose side-specific sorted offsets are O_j, replace the sign cost by max over j of (O_j−1−2j), subject only to nonnegative width; the same rank and greedy proof applies.

## Consequences for spines of unbounded length

By [Havet–Thomassé's oriented Hamiltonian path theorem](https://www.sciencedirect.com/science/article/pii/S0095895699919457), every oriented k-vertex path embeds in each k-tournament except the alternating paths paired with the directed triangle, regular tournament of order five, and Paley tournament of order seven. Thus for all spine orders k≥8, and all smaller nonexceptional oriented spines, take h=k.

* For one exterior sign, the original Sumner target holds with no extra hypothesis: s≥1. The actual bound is 2n−s−1.
* For both signs, the actual bound is `2n−2 + k − (s₋+s₊)`. In particular all orientations of a caterpillar of spine order k≥8 with at least one original leaf at *every* spine vertex meet the Sumner target. A barren spine vertex can be offset by a different spine vertex bearing both signs.
* If every spine parent has both signs, the stronger bound is `n+L−2`, i.e. order plus number of original leaves minus two. No hypothesis on positive multiplicities beyond positivity.
* For the small alternating exceptions (k=3,5,7), use h=k+1 by the same primary theorem (append an arc to obtain a path whose order is even). The raw mixed criterion then needs s₋+s₊≥k+3; we do **not** claim that all remaining mixed-sign small cases follow from this argument. Diameter≤4 and directed-spine cases also already follow from [Reid–Wormald](https://research.monash.edu/en/publications/embedding-oriented-n-trees-in-tournaments/), whose scope is confirmed in [Havet–Thomassé's median-orders paper](https://perso.ens-lyon.fr/stephan.thomasse/liste/median.pdf).

### Complete one-sign caterpillar conclusion, including k=5,7 alternating

The case k=1 is a single signed star with only one sign, hence a maximum-degree argument; n=2 is a single arc. Case k=3 alternating is already Reid–Wormald. For k=5 or 7 alternating with ≥3 sign supports, apply h=k+1 and s≥3. The remaining case has positive bundles only at the two spine endpoints. It suffices by reversal to use incoming leaves. Reserve an h=k+1 window with left wing 2I+k−3 and no right wing. A good placement needs one spine endpoint in positions 0,…,k−2, since its credit is then at most k−2; the other endpoint's credit is at most k, so with its at least one later bundle the normalized cost is also at most k−3.

Write x,y for the last two positions. If deleting x or deleting y leaves the required alternating path, we are done. Otherwise both k-tournaments are the unique exceptional regular k-tournament. For every z outside {x,y}, equality of its outdegrees in the two deletions forces z→x iff z→y. Thus the h-tournament consists of the standard regular exception and a true twin of one vertex, together with an arc between those twins. For k=5 use residues with forward differences {1,2}; for k=7 use differences {1,2,4}. Translation makes the duplicated residue 0, its twin is labeled k, and swapping the twins makes 0→k. The following explicit alternating paths give both required first signs and never use {0,k} as the endpoint pair:

| k | first arc backward | first arc forward |
|---|---|---|
| 5 | 0,3,5,4,1 | 0,1,4,5,3 |
| 7 | 0,3,4,7,2,1,5 | 0,1,4,5,3,7,6 |

Each entry checks by at most six modular comparisons. Hence **every caterpillar with all original leaves of the same direction relative to their parents meets the Sumner bound, with any oriented spine and any order**.

## Nonpath cores

The [Ceroi–Havet theorem](https://www.sciencedirect.com/science/article/pii/S0166218X03003664) gives h=k+1 for every three-leaf core on k≥5 vertices. Each of the core's three leaves has a positive exterior bundle since it is internal in T. Consequently every such core with one-sign exterior leaves meets 2n−2. In particular this includes the nonpath 5-vertex fork (three arms of lengths 2,1,1); the mixed criterion for that fork is s₋+s₊≥8.

For a 5-vertex star core, the entire one-sign exterior family also meets 2n−2. Reverse arcs if needed so all exterior leaves point in. All four peripheral core vertices have an incoming exterior bundle, and the center may have one.

* If the core is an in-star, the whole tree is an in-arborescence; use [Havet–Thomassé](https://perso.ens-lyon.fr/stephan.thomasse/liste/median.pdf).
* If the core is an out-star, the argument works for every star size k. Reserve a middle h=2k−2 and W=2I before it. The first middle vertex has k−1 middle successors by feedback. Its j-th earliest successor has offset at most 2j−1, 1≤j≤k−1, again by feedback. Select the first k−1 such successors for the periphery. Their ascending credit ranks are bounded by 1,3,…,2k−3, so their unit-multiplicity normalized requirement is at most 0, and any actual positive counts improve it. A central bundle has credit 0 and only improves the ranks.
* If both core signs occur, use h=7 and W=2I+1. Let core indegree/outdegree demands at the center be a,b>0, a+b=4. The set of vertices with indegree <a in the 7-window has size at most 2a−1 by induced averaging; analogously ≤2b−1 for bad outdegree. Their sum ≤6, so a center exists. If it is not position 0, designate position 0 as a peripheral vertex; if it is position 0, designate position 1. Either vertex can be included since its sign is one of the two positive quotas and subtracting one appropriate seat preserves feasibility. The peripheral offset order statistics are bounded by 1,4,5,6. Thus their costs `offset_j−1−2j` (0-indexed) are at most 1. If the center has a bundle, the first four offset bounds can only improve and its fifth order statistic is ≤6, which at rank 4 is harmless.

The mixed-sign pendant family on the entire 5-vertex star or fork is **not** claimed here.

## Prior comparison and verification scope

The general [Kühn–Mycroft–Osthus theorem](https://arxiv.org/abs/1010.4430) gives the Sumner target for sufficiently large order, not these uniform all-order bounds. [Benford–Montgomery's many-leaves theorem](https://arxiv.org/pdf/2207.06384), Theorem 1.1, gives (1+α)n+L for each fixed α>0 at sufficiently large n. Its Section 4 caterpillar-like construction uses directed/transitive reduced-graph spines in an asymptotic framework, not exact bounds for arbitrary spine orientations. [Ai–Lian](https://arxiv.org/abs/2608.11667) give a different explicit general leaf-count bound. A focused primary-literature search did not find the signed-support rank bound or these full leafy-spine/one-direction consequences; this is not a global priority claim. In particular there is overlap with known directed spines, diameters at most four, arborescences and bi-arborescences. The reduction is not a claim about arbitrary bare long spines.

The optional `reduced-control.py` verifies the four named twin witnesses and 46,225 abstract small offset/credit profiles without enumerating a tournament atlas. This is reproducibility support for an analytic theorem, not a Lean kernel verification. There is no new width sweep or finite-order Sumner claim.
