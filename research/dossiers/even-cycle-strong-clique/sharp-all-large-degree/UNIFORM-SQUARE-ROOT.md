# An unconditional square-root improvement to the sufficient degree cutoff

Put K=k−1 and r=floor(sqrt K). For k≥4, the exact maximum
strong-clique size in finite C₂ₖ-free graphs of degree cap Δ is

    (2k−1)Δ − binom(2k−1,2)

whenever

    Δ ≥ 7K − max(1, floor(r/80)).

The improvement is unconditional over the graph class. The proof
below is written mathematics with independent executable controls.
The previous cutoff 7K−1 is [verified in Lean](SharpExtremalNextDegree.lean);
the square-root extension is **not yet in Lean**. Constants are not
optimized.

## Existing counting setup

Use n=2k−1, q heavy roots, and deficit ℓ=n−q. The matching cap,
the all-heavy case and the coupled contact count are as in
[COUPLED-CUTOFF.md](COUPLED-CUTOFF.md). When q>k and q<n,
write B for the missing-edge graph of the heavy roots. Then
B has no simple path on ℓ+2 vertices, and e(B)≤ℓq/2. Each
nonedge of the ambient core has at least k common free
neighbors. The heavy mates are distinct and outside the
core and free set.

For ℓ≥2, the original coupled budget at 7K covers the number
of selected edges avoiding the heavy roots plus the core
density deficit. We need a saving of ℓ floor(r/80) against
that budget. Each improvement of one to e(B)'s upper bound
saves one edge. Each improvement of one to the per-light-pair
cost saves one edge per nominal slot after padding to ℓ
slots, since the new nonnegative bound also covers absent pairs.

An exact-weight 2k−4 path with two specified heavy endpoints
can be used to forbid their two mate contacts at any light
port. Lift doubled steps through distinct common free
neighbors, then close via the two mates and the port with
four edges. Thus if the prescribed path exists between every
pair in a subset L of heavy roots, every light port has at
most q−|L|+1 mate contacts. A light pair with any outside
edge has at most n−2 outside edges and no mate contacts from
the opposite endpoint. Without an outside edge it has at
most 2(q−|L|+1) contacts. For c=q−|L|≤n−3 this bounds the
coupled cost by n+c−1, a saving of q−c−1 from the previous
n+q−2. The closure uses only ordinary simple paths after
lifting; no parity assumption on the host is needed.

## Large deficits and the one-deficit case

For r<160 the claim is just the existing 7K−1 bound. Assume
r≥160. The all-heavy case is unchanged. At ℓ=1 use the
[4k−2 bound](TWO-DEFICIT-CONTACTS.md), stronger than required.

For ℓ≥r/20, let a be the number of large light pairs and
x=ℓ−a. The [refined packing](EQUALITY-STRUCTURE.md) saves
at least x min(ℓ−2,n−4)+binom(a,2). Since n≥ℓ and ℓ≥8,
this is at least binom(ℓ,2)+x(x−7)/2 ≥ binom(ℓ,2)−6.
Per slot this saves at least ℓ/2−2 ≥ r/40−2 ≥ r/80.
This applies also when q≤k, where the starting 7K
budget used the crude core deficit.

## Small deficits: remove high missing degrees

Now 2≤ℓ<r/20, so q>k. Let D=floor(q/5) and H be the
vertices of B of degree greater than D, with h=|H|.
The degree sum implies h<5ℓ. Let M be any maximal
matching of B on the remaining q−h vertices.

If |M|≥ℓ+h, take any two prescribed vertices outside H.
Discard at most two matching edges touching them, retain
ℓ+h−2 matching edges, and make each a two-vertex block.
The other surviving vertices are singleton blocks. Declare
two blocks adjacent when *all* cross pairs are ambient edges.
There are N=q−ℓ−2h+2 blocks, and each block misses at most
2D others. We have N−3≥4D: indeed q−ℓ−2h−1>
q−11ℓ−1≥4q/5, since q=2K+1−ℓ and r≥160. Thus the block
graph has minimum degree at least (N+1)/2. The
[prescribed Hamilton-path argument](TWO-DEFICIT-CONTACTS.md)
gives the path between the two prescribed singleton blocks.
Expand the blocks. It has q−h vertices and ℓ+h−2 doubled
steps, so the exact weight is q+ℓ−3=2k−4.
The saving per light-pair slot is q−h−1>r/80.

Otherwise C=H∪V(M) covers all edges of B, since a maximal
matching covers its induced graph with its endpoints.
Its size c is less than 17ℓ, hence c<17r/20.
We treat this remaining case without any restriction on
degrees in B.

## Small covers: doubled triples or a core density loss

Write L=P−C, with b=|L|=q−c. All pairs inside L are ambient
edges. Call c₀∈C *eligible* for a doubled triple if it has
at least 2c+5 B-neighbors in L. Call it *forced* if it has
fewer than 2c+5 ambient neighbors in L. All forced vertices
are eligible: b≥4c+10. In fact b≥4c+floor(ℓ/2)+10, because
q≥2r²+1−r/20, c<17r/20, ℓ<r/20 and r≥160.

Let s=floor(ℓ/2). There are at most s forced vertices.
Otherwise take s+1 such vertices in any order. Each adjacent
pair has at least b−4c−8≥s+2 common B-neighbors in L, and
each endpoint has at least as many individual B-neighbors.
Greedily choose distinct L vertices before, between and after
them, for an alternating B-path on 2s+3 vertices, containing
a path on ℓ+2 vertices. Contradiction.

For even ℓ choose s−1 eligible vertices (unless s are
forced, then choose s). For odd ℓ choose s. In either case
include all forced vertices; the only reason this choice
could fail is an insufficient total number of eligible
vertices. In that event there are at most s−1 eligible
vertices, and

    e(B) ≤ (s−1)b + c(2c+4) + binom(c,2).

The loss from ℓq/2 is at least q−(5/2)c²−4c, which is at
least K/8: substitute q≥2K+1−r/20 and c≤17r/20, so the
loss is at least (31/160)K−(69/20)r+1≥K/8 for r≥160.
Since ℓ floor(r/80) < r²/1600, this alone
supplies the required saving.

If the choice succeeds, let t be the number of chosen
vertices. Take any two distinct prescribed vertices of L.
For every vertex of C, choose two unused L vertices, avoiding
both prescribed endpoints. For a chosen C vertex both edges
of its triple are doubled. For other C vertices both are
ordinary; these vertices were not forced. The choices
succeed greedily as each relevant pool has size≥2c+5.
Concatenate the triples in any order between the prescribed
endpoints using ordinary L–L edges. Omit j=2t−ℓ+2 of the
unused L vertices (j=0 or 2 when ℓ is even, j=1 when odd),
and insert all other unused L vertices into any ordinary
edge between L vertices. There are enough to omit because
b≥2c+4. When C is empty use the edge between the prescribed
endpoints as the insertion edge. The result uses q−j vertices
and exactly 2t doubled steps, so its weight is
q−j−1+2t=q+ℓ−3=2k−4. The mate-contact saving per slot is
q−c−1 = b−1 > r/80. This completes the final branch.

The unchanged [hairy clique construction](GeneralAttainment.lean)
attains the bound at every stated degree. Thus this is an exact
extremal formula at the improved cutoff, not just a weakened
upper estimate. No compatibility with a smaller threshold is claimed.
