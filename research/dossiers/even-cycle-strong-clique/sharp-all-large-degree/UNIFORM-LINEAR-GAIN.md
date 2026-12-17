# An unconditional linear improvement to the sufficient degree cutoff

For k≥4 let K=k−1. The exact maximum strong clique in a finite
C₂ₖ-free graph of degree cap Δ is (2k−1)Δ−binom(2k−1,2) whenever

    Δ ≥ 7K − max(1, floor(K/256)).

The graph class is unrestricted beyond the forbidden cycle and
degree cap. This is a **paper proof**, not an end-to-end Lean
claim. It replaces the square-root loss by a positive linear gain.
The earlier [7K−1 cutoff](SharpExtremalNextDegree.lean) and the
[attaining graph](GeneralAttainment.lean) already pass Lean.

## Reduction to a small cover

Use the notation and budget of [the square-root argument](UNIFORM-SQUARE-ROOT.md):
n=2k−1, q heavy roots, ℓ=n−q, B the graph of ambient nonedges
on the roots, Y the heavy partners and Z the free set. The all-heavy
branch is unchanged, and for ℓ=1 the [4k−2 bound](TWO-DEFICIT-CONTACTS.md)
suffices. For K<512 the conclusion is just the earlier 7K−1 theorem.

Suppose K≥512. For ℓ≥K/64, the refined light-pair packing saves
at least binom(ℓ,2)−6. Here ℓ≥8, so per slot the saving is at
least ℓ/2−2 ≥ K/128−2 ≥ K/256. This includes q≤k.

Now 2≤ℓ<K/64, so q>k. The missing graph is P_(ℓ+2)-free and
e(B)≤ℓq/2. Delete its h vertices of degree greater than
D=floor(q/5); then h<5ℓ. Take a maximal matching of the remaining
missing graph. If it has at least ℓ+h edges, the [block contraction
argument](LOW-MISSING-DEGREE.md) from the square-root proof supplies an
exact-weight 2k−4 path between any two marked surviving roots:
use ℓ+h−2 matching blocks avoiding them and contract. The contracted
graph has N=q−ℓ−2h+2 vertices and each block misses at most 2D
others, so its minimum degree is at least (N+1)/2: indeed
N−3 ≥ q−11ℓ−1 ≥ 4q/5 ≥ 4D. Any light endpoint thus has at most
h+1 contacts to Y, giving at least q−h−1>K/256 saving per light
slot, as in the square-root proof.

Otherwise the h removed vertices together with the endpoints of
the maximal matching form a vertex cover C of B of size c<17ℓ.
The complement L of C in the heavy roots, of size b=q−c, is
an ordinary ambient clique. The next argument handles all such
covers, without a density or eligibility assumption.

## Use rich light ports as length-four replacements

Call a light pair rich if an endpoint has more than q/2 selected
contacts to Y. If more than floor(ℓ/3) light pairs are rich,
select m₀=ceil((ℓ+1)/3) of them and one rich endpoint (port)
per selected pair. The m₀ ports are distinct. Set the pool threshold
T=2c+2m₀+5. A vertex of C is called forced if it has fewer than
T ordinary ambient neighbors in L.

There are at most s=floor(ℓ/2) forced vertices. Indeed, if s+1
exist, any consecutive pair in their arbitrary order has at
least b−2(T−1) common B-neighbors in L. The individual pools at
the two ends are also at least that big. We have

    b ≥ 4c+4m₀+s+10,

since c<17ℓ, m₀≤ℓ, s≤ℓ/2, and q=2K+1−ℓ>127ℓ.
Thus every pool has at least s+2 vertices. Choose distinct ones
in the s+2 positions before, between and after the forced hubs.
The alternating missing path has 2s+3 vertices, so it contains
a P_(ℓ+2), a contradiction. Write t for the actual forced count.

Put R=ℓ+1−2t≥1, m=ceil(R/3)≤m₀ and j=3m−R∈{0,1,2}.
Use any m of the selected ports. For each port choose two roots in
L with partners that it contacts, avoiding all earlier chosen roots.
This is possible: each port has more than q/2−c such roots and
q/2−c≥2m₀. Mark the ordinary edge joining its two chosen roots
as a two-vertex block. It can later be replaced by the four-edge
path root → mate → port → mate → root, adding three edges.

For each vertex of C choose two more unused L vertices. For a
forced one choose two B-neighbors, otherwise two ambient neighbors.
Each relevant pool has size at least T (forced vertices have at
least b−(T−1) B-neighbors). At most 2m+2c−1 vertices of L
are forbidden before each choice. Thus form a three-vertex block
through each hub. The two transitions are both doubled for the t
forced hubs, otherwise both ordinary.

Order all marked two-vertex blocks and three-vertex blocks around
a cycle. Put all remaining L vertices except any j into the order
as singletons. There are enough unused L vertices since
b≥2c+2m+3. Between blocks and singletons all steps are ordinary
L–L steps. Each chosen root occurs once; in particular the two
roots of a marked block are not used in any triple. Expand the
2t doubles using distinct common free neighbors, then expand each
marked edge through its two mates and its light port. The free
neighbors lie outside the matching. The mates are distinct and
lie outside the core, and the distinct light ports are not among
those mates. Hence expansions produce an ordinary simple cycle,
not merely a closed walk. Its length is

    q−j + 2t + 3m = q+ℓ+1 = 2k,

a contradiction.

## Final count

Therefore there are at most floor(ℓ/3) rich pairs. A nonrich
pair with an outside edge has at most n−2 outside edges and
at most floor(q/2) mate contacts: the opposite endpoint has
zero mate contacts by five-edge augmentation. With no outside
edge it has at most 2 floor(q/2) mate contacts, also at most
n−2+floor(q/2) since ℓ≥2. Each nonrich slot then saves at least
ceil(q/2) from the nominal n+q−2 contact budget. Absent slots
can be counted as nonrich with zero cost. Keeping the original
upper bound on internal light edges and the original core
density, the total saving is at least

    (ℓ−floor(ℓ/3)) ceil(q/2) ≥ ℓq/3 > ℓK/256.

This supplies the needed gain in the last branch. The existing
attaining family is valid throughout, so the result is exact.
No assertion about the optimal cutoff is made.
