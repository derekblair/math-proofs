# Degree cap eight: exact C10-free strong-clique maximum 39

The [Lean theorem](../../../lean/MathProofs/C10StrongClique.lean)
`C10Profile.exact_eight` proves the full result. For matching number six
it uses a [minimum-support argument](../../../lean/MathProofs/C10StrongClique/Sparse/Minimum.lean)
and kernel-checked certificates, independently of the external replay
below. The 39-edge attainment
[is verified in Lean](https://github.com/derekblair/math-proofs/blob/d07694461fc06a40e417fdf09cc62a88ad5baa9c/research/dossiers/even-cycle-strong-clique/OneChordCounterexample.lean#L396).
The optional `python3 witness8.py` independently checks a different
19-vertex attainment with 51 ambient edges: all of K8,4 and four/three
spokes at two hubs on the larger side are selected, while the twelve
bridges between the two new endpoint sets are not selected.
The conjecture's original expression gives
36 at this cap.

## Matchings of size six through eight

Choose a maximum matching of selected edges. The replay first builds
paired scaffolds and then every allowable ambient completion on their
vertices, identifying only pair-preserving isomorphisms. No
nine-matching scaffold fits degree cap eight. At sizes six, seven and
eight the complete ambient support totals are 248,896, 1,675 and 5.

The routine uses the exact compatible inside clique number and two
independent exterior relaxations: per-matched-pair true-spoke degree
room, and packing support contact masks against all available degree
slots. These are upper bounds even when the exterior vertices could
never coexist in a C10-free graph. When a relaxation leaves a possible
40-edge clique, enumerate distinct outside vertices (with repeated
types allowed) and every nonempty usable subset of true spokes in each
contact mask. Adjacency between two outside vertices is included if
some pair of their selected spokes otherwise fails strength. All other
outside edges can be deleted. Reject excess degree and any 10-cycle
through the newly added vertex, using the exact eight-edge simple-path
test between its neighbors in the earlier projection. The matching
augmentation rule forbids two selected spokes with different outside
endpoints rooted at opposite ports of a pair. The compatible
internal-edge clique is recomputed at each step. Every retained
exterior vertex uses nonzero support degree room, so the search
does not put an artificial bound on the order of the ambient graph.

The hairy K7 support is handled by the [large-degree proof](README.md):
the bound there is 7Δ−20 = 36. The hairy K6 support uses the
[carrier lemma](DEGREE7.md): two leaf carriers cannot have distinct
leaf indices in their combined contact sets. If there is more than
one carrier, each must touch the same other five cores, which each
have at most two spare slots at cap eight. Thus there are at most
two selected edges avoiding the core in that case. With only one
carrier there are at most six. In all cases the sum of the six ambient
core degrees minus the 15 inside edges and plus six exterior spokes
gives at most 39.

Run `node check_cap8_supports.js` for the exhaustive support replay.
The only nonhairy supports requiring an expanded projection search
have six matched pairs. All three are identified in the source and
the replay compares their full graphs up to pair-preserving isomorphism.
The three projections expand 7, 15 and 1,215 branches, respectively.
The complete exact output is in `exact-cap8-support.log`.

## Matchings of size at most five

Use Tutte–Berge in H. Let (U) be a witnessing vertex set, (k) the
matching number, (d=k-|U|), and for each component (C) of (H-U)
put j_C = ⌊|C|/2⌋. Then ∑ j_C = d. Bound edges
meeting the set by (8|U|) and those in each component by
j_C(2j_C + 1). For k ≤ 4, the totals are bounded by
32, 27, 26, 29 and 36 for (d=0,1,2,3,4) respectively. For (k=5)
the cases (d=1,2,3) give at most 35, 34 and 37. The other cases follow.

- **d=0.** Forty selected edges would saturate an ambient independent
  five-vertex cover, each with eight true neighbors. If a pair of
  cover vertices has at most four common ambient neighbors, choose
  four exclusive true neighbors for each one. Strong adjacency
  forces all 16 cross edges between those two groups. With the
  cover vertices this contains K5,5 minus one edge, and thus C10.
  So each cover pair has at least five common neighbors. Take any
  cyclic order of the five cover vertices and use distinct common
  neighbors for its five consecutive pairs, also forming C10.
- **d=4.** To reach 40 there must be a nine-vertex component with at
  least 32 selected edges: leaving at most eight for the sole old
  vertex, all smaller components or splits fall short. At most four
  ambient pairs are missing on the nine vertices. For a nonedge
  its ends have degree sum at least 11, satisfying Ore's Hamilton-
  connected degree sum of 10. Any outsider meeting two of them
  would yield C10 through a spanning core path. Therefore an edge
  lying wholly outside could not be strong to all inside selected
  edges (its endpoints together touch at most two core vertices).
  The sole old vertex adds at most one edge, so the total is at
  most 37.
- **d=5.** A split has no more than 39 edges by the component bounds.
  Otherwise a component of order at most 11 would have at least
  40 edges. Its ambient induced graph has circumference at most
  nine, since an 11-vertex Hamiltonian graph with at least 40 edges
  would contain C10 by [Bondy's theorem](https://www.sciencedirect.com/science/article/pii/0095895671900165).
  Use the [block argument](DEGREE9.md): a block with two disjoint
  selected edges forces all other selected edges to be spokes
  into it, at most one for each remaining vertex. If there is
  no such block the total is at most 15. A block of order at most
  nine has at most 36 edges plus two spokes at order nine, or at
  most 31 including spokes for smaller order. At orders ten and
  eleven the bounds including spokes are 33 and 35 by
  [Kopylov's theorem](https://arxiv.org/html/1704.02866#Thmtheorem1.3).
  All cases fall short of 40.
