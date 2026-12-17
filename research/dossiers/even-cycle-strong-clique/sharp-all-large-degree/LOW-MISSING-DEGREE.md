# Prescribed paths versus density in low-missing-degree cores

Let the heavy core have q roots and deficit ℓ=2k−1−q≥2, with
q>k. This note establishes a structural branch of the strong-clique
upper bound, not a new uniform or Lean cutoff. If k≥13 and the
missing-edge graph B on the heavy roots has maximum degree at most
q/8, the sharp upper bound holds for this branch at

    Δ ≥ 7(k−1) − floor((k−1)/4).

## Matching versus missing-density dichotomy

More generally, let D be the maximum degree of B and assume
q−ℓ−1 ≥ 4D. Take any maximal matching in B. If it has fewer
than ℓ edges, its endpoints cover B. Hence

    e(B) ≤ 2(ℓ−1)D.

Otherwise, for any two prescribed distinct roots u,v, remove from
the matching any edges touching them and retain exactly ℓ−2
matching edges. Make each retained edge a two-vertex block.
Every other vertex is a singleton block, in particular u and v.
Declare two blocks adjacent in the ordinary auxiliary graph if
every pair between them is an ambient edge, not a B-edge.

A block of size at most two misses at most 2D blocks. The
auxiliary graph has N=q−ℓ+2 vertices and minimum degree
at least N−1−2D≥(N+1)/2. The degree-sum closure argument in
[TWO-DEFICIT-CONTACTS.md](TWO-DEFICIT-CONTACTS.md) gives a
Hamilton path from the singleton u to the singleton v.
Expand each two-vertex block in either order. The sequence
uses all q roots, has exactly ℓ−2 doubled steps, and thus
has weight q−1+ℓ−2=2k−4. With two mate contacts from a light
endpoint, the usual four-edge return would close this path
into a C₂ₖ after lifting. Therefore every light endpoint has at
most one mate contact in the matching-large case.

The proof makes no assumption about the parity of ℓ or about
longest paths in B. The C₂ₖ-free heavy-core setting is only
used for lifting and for the original complementary density
budget.

## Applying the dichotomy

Put K=k−1. If q−ℓ−1≥4D and D≤q/8, the small matching branch
has e(B)≤(ℓ−1)q/4, at least ℓq/4 below the previous upper bound
ℓq/2. This supplies at least ℓ floor(K/4) extra edges of saving
relative to the nominal degree 7K. The other branch yields the
port cap and saves ℓ(q−1), again enough by q>k.

If q−ℓ−1<4D≤q/2, then q<2ℓ+2. With n=q+ℓ=2K+1 this gives
3ℓ>2K−1, so ℓ≥ceil(2K/3)≥8. Independently of B, the large-pair
refinement saves at least binom(ℓ,2)−1. For K≥12 this suffices:
per deficit slot the saving is (ℓ−1)/2−1/ℓ, at least
K/3−1/2−1/8≥K/4. This proves the displayed branch cutoff.

The check implements the actual block contraction and a closure
reversal to find the prescribed Hamilton path. It also validates
the integer threshold through k=3000. No claim is made for
high-missing-degree cores not covered by a different argument.
