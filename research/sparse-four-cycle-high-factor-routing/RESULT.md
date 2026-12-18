# Sparse high-factor routing for exact four-cycle counts

This is an exact instance-adaptive refinement of the mixed term of PR
#254, not an improved unrestricted worst-case exponent. It neither
assumes nor certifies sparsity of a matrix product. Inputs may be
signed. The rest of the C4 computation and its pioneer references
are those in #254, including [WWWY, Lemma 4.2](https://theory.stanford.edu/~virgi/fournodes.pdf).

## Contract by support of the *middle* factor

Start with the #254 degree split: H contains vertices of degree at
least Δ=m^a, M those between E=m^(a/2) and Δ, and L the rest.
Set A=A_M,H, B=A_H,H, S=(A_M,L A_L,H)+(A_M,M A_M,H)/2.
The mixed contribution is the entrywise pairing ⟨A B,S⟩.
Enumerate weak wedges to construct a dictionary for S in O(mΔ)
arithmetic operations; topology-only storage can retain canceled
entries at the same upper bound. Standard half factors are interpreted
over fields of odd characteristic, or doubled before integer output.

Partition H into blocks H_i of size ≤m^b. Restrict B to any selected
core of ordered entries, routing the remainder independently below.
For every occupied directed block pair (i,j), form only the product

    X_ij = A[:,H_i] B[H_i,H_j].
    Answer_ij = sum_(x,z): z∈H_j  X_ij[x,z] S[x,z].

Product panels are processed independently; X_ij is discarded after
one scalar extraction. Dense factors may be initialized directly in
their local shape, using sparse dictionaries. For each occupied pair
keep the list of marked weak entries in H_j (computed once and reused,
not squared). If no weak entry lands in H_j, omit the entire tile.
Disjointness of B entries and distributivity give the identity; no
hypothesis on the density of any X_ij is used. Any vertex partitions
and choice of B core work, including unbalanced blocks. Choices
dependent on nonzero weights still work for the scalar pointwise;
for a gradient claim fix all scopes from topology instead.

For ordered residual B edge (u,z), form its scalar by scanning the
smaller of supports of A[:,u] and S[:,z], looking up the other
dictionary, and multiply by B[u,z]. The exact additional charge is
up to sorting/logs

    R = sum_(u,z) in residual min(deg_A_col(u),deg_S_col(z)).

One may upper bound R by the sum of A-column degrees alone, which
avoids any assumption about signed cancellation. If the witness set
for S is used rather than actual sparse support then the bound and
the selected mode remain independent of weights.

For tile occupancy d and indegrees d^-_j in the directed quotient,
weak lookup work is at most

    Xi = sum_(x,z) with a weak witness d^-_block(z).

The mixed time bound is min(the full #254 rectangle charge, the sum
of local rectangular charges plus Xi+R) in addition to construction
of S. It is known from the input structure before invoking the
matrix backend. Padding local dimensions to their structural caps
also provides a uniform explicit fallback and dense input/output
initialization is no more expensive than the per-tile charge.
Only single-tile dense output storage is needed at one time; small
tiling is not in general a linear workspace claim.

## A concrete certified regime

Suppose the high partition (or a verifiable assignment of blocks)
is supplied or found within the stated budget. Take Δ=m^(.43)
and E=m^(.215); there are O(m^.57) high and O(m^.785) medium
vertices. Use O(m^(.57−.47)) blocks of size O(m^.47).
Suppose each quotient column has at most O(m^.004) occupied
incoming core blocks. Thus d=O(m^.104) and the crude bound Xi=O(m^1.434) follows from
the mΔ weak-support bound, but *no extra Xi term is needed*: for each
tile (i,j), Xi on that tile is at most |M||H_j|, already
included in both its dense output initialization and its
multiplication charge. In particular this works even when every
weak-support entry to H_j must be inspected. Assume residual
combined dot-product scan cost R=O(m^1.43) or no residual.

The standard all-field rectangular curve from [Amanov, van den Berg
and Zuiddam, Corollary 4.17](https://arxiv.org/html/2610.30054v1)
bounds the local (m^.785,m^.47,m^.47) product by

    W(.785,.47,.47)=.785+.47+.47^2/(4*.785).

Hence the mixed core total exponent is at most 1.4293503185
(1.4253503185 with bounded quotient indegree). Other cases of #254
cost at most m^(1+.43) + m^((9/4)*.57). This proves full
O(m^(1.43+ε)) for the stated structural scope. O(log m)-bit
integer weights can be handled by the same fixed-moduli and CRT
bounds as #254 (weights must fit a fixed polynomial in m). Isolated
vertex scan, when explicitly required by the input format, adds
O(n). No claim about independently locating a good partition is
required: verify an assignment in a graph pass or use the
unrestricted #254 fallback.

For comparison, a direct high-centered strong-product wedge
enumeration has charge sum_u deg_A_col(u) deg_B_row(u), which can
have exponent 1.47 even within this scope. Locality does not imply
that the strong product is sparse. The independent family below
makes both distinctions simultaneously.

## Exact asymptotic witness against two unhelpful simplifications

Use an integer parameter t≥2 and Δ of order t^86, so all quantities
below are integral at edge scale m=Θ(t^200); apply constants in
degree thresholds to place all named colors in the intended bands.
There are K=t^20 corresponding high block pairs, each first part
of size t^86 and second part of size t^94, connected completely
inside each paired tile, with no inter-tile high edges. Thus the
high factor has Θ(t^200) edges, maximum block width t^94,
and quotient degree 1. Take N=t^157 low first vertices. Give each
such vertex t^43 distinct neighbors across the first high
vertices, using at least one neighbor in every high block:
for row i, use residues it^23+j mod t^86 for j=0,...,t^23−1 inside
each high block. Then each first high vertex has roughly t^94
first-low neighbors by cyclic distribution; each high second
vertex has already t^86 high neighbors. Use 2t^23 neighbors
instead of t^23 in each high block if needed to fix the low
threshold constants. Every low row reaches every high second
column through the high factor, and the high-centered strong scan
from first highs uses Θ(t^294) terms. The output size is
t^(157+114)=t^271, i.e. m^1.355. In particular the older
true-product support assumption O(m^1.25) is not satisfied.

The weak factor can also be large, with no different exponents.
Put g=t^71, J=t^86, B0=t^43. Index both low parts by (i,j) in
Z_g × [J]. Partition the second-high vertices arbitrarily into
g groups of B0 vertices. Low-second (k,j) is joined to the
private B0 second-high vertices of its k-group; low-first (i,j)
is joined to low-second (i+s,j) for every 0≤s<B0.
The low-second degree is exactly 2B0 and each low-first has
3B0 neighbors after doubling the strong degree above, so use a
tiny threshold of 2B0 with the ≤ convention there. Each low-first
row marks exactly B0² columns; every second-high column has
exactly J B0=t^129 marked rows and every strong first-high
column has exactly 2t^94 low-first adjacent rows. The last exact
degree follows because the consecutive blocks of t^23 residues
partition Z_(t^86), and each is visited exactly t^94 times.
Thus even the smaller-list residual dot-product rule applied to
the complete high factor (without any tiling) scans Θ(t^294)
entries. All edges are simple, contribute only Θ(t^200) total
edges, and positive unit weights give the claimed actual support.
This is a comparison to two particular scan charges and a
product-support promise, not a lower bound on other methods or
on better degree thresholds.

At the previous expanding family, HH comprised length-A cyclic
bands, so its HH quotient under contiguous B²-sized blocks also
has bounded indegree regardless of the row expansion. The new
rotated route charges its mixed scalar 1.4018350941 rather than
1.4401835094 at the original old thresholds. This is compatible
with the dense row-projection frontier because the new blocks
split the inner axis instead of partitioning only the rows.

## Scope and primary comparison

The general #254 remains a plug-in improvement over the earlier
explicit 16/11 bound discussed in
[Range Queries for Permutation Pattern Matching, §1.3](https://arxiv.org/pdf/2610.25467)
without a locality promise. This packet does not supersede it
universally. It also does not pass a wanted mask to 
[Graia's deterministic FSMM](https://arxiv.org/abs/2608.18496),
which requires actual product sparsity. The routing identity
is distributivity and should not be advertised as priority.
The independent replay compares signed routed contractions,
arbitrary residuals, and full C4 totals to literal cycles.
