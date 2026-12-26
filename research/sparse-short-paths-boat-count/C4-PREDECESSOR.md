# Rectangle-aware sparse exact four-cycle counting

For a simple undirected graph with m edges (and no cost for unspecified
isolates), the exact number of noninduced four-cycles can be computed
deterministically in time

    O(m^((13−sqrt(19))/6+ε)) = O(m^(1.4401835094…+ε)),

for every fixed ε>0 in the O(log m)-bit word RAM. Include O(n) for an
explicitly scanned roster of n vertices. Noninduced means four distinct
vertices and a selected cyclic edge set; for example K4 contributes
three. The same field-arithmetic bound computes the signed quartic
cycle-weight polynomial, and all its edge incidences, on a fixed
input support. Polynomially bounded integer weights also fit the
word-RAM algorithm.

The exact same scalar model benchmark is
[Vassilevska Williams, Wang, Williams, Yu, SODA 2015, Lemma 4.2](https://theory.stanford.edu/~virgi/fournodes.pdf)
with exponent (4ω−1)/(2ω+1). The October 2026 paper
[Range Queries for Permutation Pattern Matching, §1.3](https://arxiv.org/pdf/2610.25467)
still cites that count bound and plugs in ω≤9/4 to get 16/11=1.454545…
(rounding to 1.455). The progress is a rectangle-aware re-optimization
of the published three-tier cycle split, not a new square algorithm
or priority assertion. A search found no earlier statement of this
particular exponent. The stated estimate is smaller than the named
strong exact bound, not just a comparison to cubic enumeration,
to detection, to listing with an output-size term, or to induced
counting. [Abboud–Khoury–Leibowitz–Safier, Open Question 19](https://drops.dagstuhl.de/storage/00lipics/lipics-vol284-fsttcs2023/LIPIcs.FSTTCS.2023.25/LIPIcs.FSTTCS.2023.25.pdf)
asks whether the sparse exponent can go all the way down to
2ω/(ω+1)=18/13 with the new square exponent; that remains open here.

## Exact cycle partition, including signed weights

Treat each supplied undirected edge weight as a variable shared by
the two adjacency positions, fix all nonedges to zero, and ignore
isolates. The partitions depend on the supplied topology, not on
whether an evaluated edge weight vanishes. Use high H of degree
>Δ, medium M of degree >E and ≤Δ, and tiny L of degree ≤E,
with U=M∪L. Then |H|≤2m/Δ and |M|≤2m/E.

For distinct x,y and a possible center set C write
S_C(x,y)=Σ_{v∈C} (w_{xv}w_{vy}) and
Q_C(x,y)=Σ_{v∈C} (w_{xv}w_{vy})². The common-center-pair
weight is E_C(x,y)=(S_C²−Q_C)/2 by excluding identical
centers. The diagonal is zero in the adjacency and not inspected
in the endpoint enumeration, so witnesses produce four distinct
vertices. Allocate a sparse dictionary for S_M,S_L,Q_U by
enumerating all pairs of neighbors at all centers in U.
There are O(mΔ) insertions, since every center degree≤Δ.
A missing dictionary value is zero. Table structure is fixed by
enumerated topology, not by cancellations after evaluation.

The disjoint cycle partition is as follows.

1. **All H.** Compute S_H and Q_H on H×H by two square products,
   the second from the entrywise-square adjacency. Sum E_H over
   unordered endpoint pairs and divide by two for the two diagonals.
2. **Two opposite U.** Iterate the sparse endpoint dictionary and
   sum E_U, with coefficient 1/2 if both endpoints are in U and
   coefficient one otherwise. A cycle counted on both diagonals
   has all vertices in U, and only those receive the correction.
3. **Exactly three H.** Sum S_H(x,y)S_U(x,y) over unordered
   H endpoint pairs, using tables already built. One diagonal
   has two H endpoints and two centers of opposite membership.
4. **Exactly two adjacent H, at least one M outside H.**
   Compute S_H(x,h) for x∈M,h∈H by the shape (M,H,H).
   Sum S_H(x,h)(S_L(x,h)+S_M(x,h)/2) over this rectangle.
   With one M and one L outside H, exactly one diagonal qualifies.
   With two M, both qualify and the 1/2 compensates.
5. **Exactly two adjacent H, both L outside H.** For each undirected
   L–L edge x<y, enumerate r∈N_H(x), s∈N_H(y); require r≠s
   and rs an edge. Add w_xy w_xr w_ys w_rs. The orientation of
   x<y is fixed and every surviving choice determines a different
   cycle. This costs at most mE² neighbor pairs.

There are no gaps: a cycle not all high or with three high has
at least two outside H; either an opposite pair or exactly two
outside H adjacent. The construction is therefore a symbolic
identity for the quartic C4 polynomial, not just equality on
unweighted graphs. Each sparse dictionary scan and each dense
readback is budgeted. Topology preprocessing and sorting incur
only logarithmic overhead.

## Rectangular balance and exact arithmetic

Let Δ=m^a and E≈sqrt(Δ). The arithmetic budget, up to
logarithmic factors and m^ε, is

    mΔ + (m/Δ)^(9/4) + MM(m/E,m/Δ,m/Δ).

The true last dimension is m/E=m/sqrt(Δ): it counts all medium
vertices, not m/Δ. Compare the displayed ambiguous sqrt expression
in the published case IV(a) against their own degree threshold
and the explicitly stated M–H endpoint pairs. No square padding
is necessary. By [Amanov–van den Berg–Zuiddam, Theorem 1.2
and Corollary 4.17](https://arxiv.org/html/2610.30054v1), the shape
with equal dimensions m^(1−a) and one dimension m^(1−a/2)
has exponent

    (1−a) + (1−a/2) + (1−a)^2/(4(1−a/2)).

Balancing it against 1+a gives 3a²−7a+2.5=0, with selected
root a=(7−sqrt(19))/6. Indeed direct multiplication of
1+a=2−3a/2+(1−a)^2/(4−2a) gives
6a²−14a+5=0. At this a, (9/4)(1−a)<1+a, and all
input/output dimensions are included by the rectangular bound.
Thus the claimed exponent follows. The previous generic formula
with square ω=9/4 gives 16/11; the improvement is about 0.01436
in the exponent even with the same square exponent.

Use fixed rational bilinear schemes for the few shapes and tolerance,
recursively tensoring each to padded input sizes. Their denominator
primes are fixed, so for sufficiently large m reduce the schemes
modulo any prime in [c m,2c m] for a fixed c≥2. Exact weighted
sums need no nonvanishing inference and tolerate cancellation.
For exact integers use enough distinct such primes in disjoint
fixed-scale intervals: CRT recovers the count, bounded by m²
since each cycle contains two opposite edge pairs and a given
pair has at most two completions. Polynomially bounded signed
weights give absolute count at most m² max(1,max_e|w_e|)^4,
so only constantly many primes are needed for a fixed weight bound,
switching to the centered CRT representative. Deterministic sieving
to a fixed constant times m is within preprocessing cost. Field
operations and indices have O(log m) bit width. For field arithmetic
use any characteristic different from two and the appropriate
fixed schemes directly. No arbitrary signed-input cancellation
assumption is needed.

Since the symbolic polynomial is multilinear in the edge variables,
its derivative in w_e is the sum of products of the *other* three
weights over cycles containing e, exactly the incremental scalar
delta divided by the update amount and defined even at weight zero.
Multiplying the derivative by w_e gives the weighted incidence.
The sparse topology decisions and precomputed matrix wiring do
not depend on weight values. Hence [Baur–Strassen reverse
differentiation](https://web.vu.lt/mif/s.jukna/tropical/Baur-Strassen.pdf)
computes all m derivatives at the same arithmetic exponent. This
does not assert a new prior benchmark for signed per-edge counting
under arbitrary field inputs. The unweighted δ at all-one weights
is exactly the per-edge noninduced C4 count.

The known near-linear reductions of
[Dudek–Gawrychowski, ISAAC 2020](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ISAAC.2020.23)
give the same 1.440183… upper exponent for scalar exact hard
4-pattern counts in permutations. Their
[quartet-distance reduction](https://arxiv.org/abs/1811.06244)
also applies with its stated polylogarithmic overhead (see exact
scope in that paper). Neither transfer implies faster listing,
ranked enumeration, induced count, or new unconditional lower bounds.

## Replay and remaining bottleneck

Run `python3 verify.py`. It checks the signed exact counts against
literal independent four-cycle enumeration, includes complete K4,
all class patterns, zero-weight support edges and gradients from
exact directional finite differences (valid by multilinearity), then checks rational exponent bounds.
This verifies the partition and arithmetic, not an implementation
or timing of the theoretical fast rectangular backend. No Lean proof.

A remaining target below 1.44018 is the mixed pair table with
leaf-endpoints only on the nonzero low-wedge mask. With E larger
to reduce M, the direct L–L middle-edge enumeration costs m E²
and is already too expensive; with E=√Δ and smaller Δ, the dense
H×H×M product is the dominant charge. Both sparse input support
and selected output support would need to be exploited simultaneously.
The actual product can be dense and the sparse low-wedge dictionary
is only a query mask, so the fully sparse product theorem is not
directly applicable.
