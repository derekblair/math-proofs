# Sharp strong-clique bound for C6-free graphs, degree at least five

**Claim.** For every integer degree cap Δ ≥ 5, the maximum strong-clique
size in a finite simple C6-free graph of maximum degree at most Δ is
5Δ − 10. Two edges are strong-adjacent if they share an endpoint or
there is an ambient edge between their endpoint sets. C6-free excludes
ordinary cycles, not just induced cycles. The universal upper bound and the attaining construction are
[verified end to end in Lean](C6Sharp.lean). The finite calculation
below also has an independent exact replay. No priority claim.

This is the repaired degree range of the C6 instance of
[Cames van Batenburg–Kang–Pirot, Conjecture 7](https://arxiv.org/html/1903.06087#S1).
The original range includes degree four, where the one-chord construction
has 11 edges, more than the predicted 10. This dossier concerns the positive
upper bound at degrees at least five, not the counterexample.

## Proof

Let H contain exactly the selected strong-clique edges, G be the ambient
graph, and k be the size of a maximum matching in H. Unmatched vertices
form an independent set in H. Between each two matched edges there is at
least one ambient cross-edge. Choose one per pair. Up to permutations of
the matched pairs and swaps within them, the numbers of C6-free minimal
scaffolds for k=1,…,6 are 1, 1, 3, 4, 1, 0. To extend the previous stage,
add the new matched edge and choose one of four cross-edges for each old
matched edge. Reject any prefix containing a C6. The empty stage at six
implies k ≤ 5. At five the unique scaffold is a K5 with one private pendant
edge at each core vertex.

If k=5, a noncore vertex cannot meet two distinct matched pairs by
adjacency. For two core neighbors use a four-edge path in the K5; for
one core and one leaf use a three-edge core path and that leaf's spoke;
for two leaves use a two-edge core path and the two spokes. In each case
adding the two adjacencies to the noncore vertex makes a C6. A noncore
vertex equal to a selected leaf already meets its own pair by its spoke.
Thus an H-edge with two noncore endpoints can be strong-adjacent to at
most two of the five paired edges, a contradiction. The five cores cover
every H-edge, so their degree sum less the ten internal K5 edges bounds
the size by 5Δ − 10. Equality is attained by K5 with Δ − 4 private leaves
at each core. All selected edges are strong and every cycle stays in K5.

For any k, a matched pair cannot have two distinct H-neighbors outside
the support, one attached to each endpoint, as that gives a larger
matching. Select one endpoint from each pair to cover all exterior
H-edges except possibly one per pair. At most binom(k,2) internal
edges avoid these k selected vertices. This gives
|E(H)| ≤ kΔ + k + binom(k,2), which suffices for k≤2, for k=3 with Δ≥8,
and for k=4 with Δ≥20.

For the remaining caps, exhaust ambient completions of the paired
scaffolds. The only edges available to add are those not already
present; prune a present branch whenever its new edge closes a
five-edge simple path. There are 30 paired charts for k=3 and 15 for
k=4. For a chart, let Z count internal ambient edges that can meet all
the paired edges by endpoint equality or adjacency. This bounds
the count of internal H-edges. An exterior vertex has a contact mask A
of its adjacent support vertices. Reject A if it closes a four-edge
support path to a C6 or violates degree room. Each possible H-port in
A must meet all matched pairs via the union of A and the port's closed
support neighborhood. Write P(A) for those allowed ports.

For opposite ports in one matched pair, if both occur then each sees
the same single exterior H-neighbor, by maximum cardinality. Otherwise
one side bounds the number of exterior H-edges by its remaining ambient
degree room. The exact computation adds Z to the sum, over pairs, of
the maximum of those two active rooms and two if an admitted row can
use both ports. This works for 308 of the 315 chart/cap pairs.

One other pair is closed by a weighted count of support incidences.
For the last six, split as needed on incompatible exterior masks. When
two masks create a C6 on the support plus their two modeled
exterior vertices, at least one is absent in the graph. No edge between
the exterior vertices is assumed. At each leaf, use the paired bound
or assign nonnegative integer weights to support vertices. A mask
with weight at least |P(A)| is covered by the weighted degree room.
A deficient mask may be charged its deficit once if two copies of
that mask form a C6. The replay checks no residual leaves remain.
No external optimizer or bound on the number of exterior vertices is
used.

## Reproduce

```sh
python3 c6_simplify.py
sha256sum -c SHA256SUMS
# From a shell with Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 in LEAN_PATH:
lean C6Sharp.lean
lean C6CapThreeWitness.lean
```

The exact replay prints the complete atlas size, cap coverage and the
split/charge routes for the last six cases. The Lean source is standalone
with Mathlib. In addition to `no_six_pairs` and
`card_edges_le_of_matching_five`, it verifies `normalized_support3` and
`normalized_support4`: every actual matching of the indicated size has
one of the recorded induced supports, preserving selected pairs and the
exact set of endpoints. These theorems use only `propext`,
`Classical.choice` and `Quot.sound`. The full source checks all 315 chart/cap cases and proves
`strong_clique_c6_upper` at line 6318 and `strong_clique_c6_attains` at
line 6493. No external enumerator is trusted by the Lean proof. The
[degree-three attaining graph](C6CapThreeWitness.lean) also passes Lean;
the [low-degree upper bounds](LOW-DEGREES.md) at caps three and four
remain independently checked exact computations, not Lean proofs.
