# Minimal-defect graceful bridge splitting

Let L and H be connected simple graphs with one degree-two root each and
all other vertices cubic. Join the roots with a bridge. Write m_L,m_H for
internal edge counts, M=m_L+m_H+1, τ=m_H−maxcut(H), K=m_H−τ and t=M−K.
A split is an ordinary graceful labeling with bridge difference t, all
differences t+1 through M on H, and τ low differences S also on H. L
then uses exactly [1,t−1] minus S; no choice of S is fixed in the search.
The general existence claim is open; this file presents exact reductions
and finite positive tests, not an all-orders solution.

## Balanced high-side normal form (M≤2t)

1. Every edge of difference >t crosses the cut at M/2. H contains exactly
   K such edges, the maximum possible cut size. Thus every high edge of
   difference ≤t is an uncut defect of this same maximum cut.
2. The retained cut graph is connected: flipping one of its components
   would turn every original edge to another component into a retained
   edge, losing none. Since H is connected, at least one edge would be
   gained if the retained cut graph were disconnected.
3. The defects form a matching: if a vertex touched two defects, changing
   its side would gain at least two edges and lose at most one.
4. In the retained bipartition, every vertex is incident to a high edge,
   so its actual label lies in one of two tails, either x∈[0,K−1] or
   M−y with y∈[0,K−1]. A retained edge has deficit x+y. The deficits
   must cover [0,K−1] exactly once. Equivalently, replacing y by K−1−y
   gives within-partition injective **bigraceful** labels on the cut graph
   in the Ringel–Lladó–Serra sense, not necessarily an ordinary alpha
   graceful labeling. See [Lladó–López's primary paper](https://doi.org/10.1002/jgt.20024)
   for the bigraceful framework.
5. If the high root is at lower-tail coordinate s, the bridge difference
   t forces the low root to s+t, opposite-tail coordinate K−s. Reflection
   handles the other root orientation. The low root must not collide with
   H. The remaining L problem is exactly to use the complement of the
   occupied H labels and the edge difference set [1,t−1] minus the
   computed H defect set. Outside these tests nothing is left to verify,
   so this is equivalent, not just necessary. The three interface values
   (H vertex label mask, H defect mask, forced L root label) fully specify
   the remaining problem and support a sound failure cache.

Putting the root in part A of the max cut and writing p,q for defect
counts in A,B, equality of the two cross-degree sums gives
3(|A|−|B|)−1=2(p−q). In particular τ=1 has the sole defect in A,
τ=2 has both defects in B, and τ=3 has (p,q)=(2,1).

## Exact fixed five-vertex high side

The only simple connected degree-(3,3,3,3,2) graph is K₂,₃ plus an edge
between two vertices in the three-part, the third being the degree-two
root. Its unique maximum cut up to complement retains K₂,₃ (both
triangles would need to lose an edge, and their unique shared edge is
the added one). Here K=6, M≥15, so the balanced form applies.

The two-tail deviations on the two-part are {0,d} and on the three-part
are Y={0,b,c}, up to within-partition permutations. Minima are zero
because the top edge has deficit zero. The disjoint sets Y and Y+d must
cover [0,5]. In each residue class modulo d the chain must have even
length, since there each consecutive pair is matched by translation
by d. Checking d∈[1,5] leaves d=1 with Y={0,2,4}, and d=3 with
Y={0,1,2}. Therefore S can only be {1}, {2}, or {4}, never {3}.
Choosing the high root value on the three-part reduces this case to six
explicit small placements, each with known L root and two exclusion
masks. This exact reduction does not assert arbitrary L has a solution.

## Reproducible finite positives and a search stress case

Catalogues use the pinned nauty geng source in the earlier cubic order
packet: for n odd, m=(3n−1)/2, run `geng -q -c -d2 -D3 n m:m`.
The degree sum forces a unique root. Side class counts for n=5,7,9,11,13,15
are 1,4,19,114,839,7618. An unordered pair of such sides specifies the
isomorphism type of a graph with a distinguished bridge, not necessarily
a unique underlying graph across different pairs.

- All 1,709 unordered side pairs through total graph order 18 have at
  least one positive orientation (870 + 839).
- All 13,140 rooted-side pairs at total graph order 20 have a positive
  split with the smaller side high. All last six initially capped
  searches later produced positive certificates.
- All 6,555 pairs with both sides order 11 have a positive split. This is
  not complete coverage of all order-22 graphs.
- All 839 diagonal pairs with one order-13 rooted graph repeated have a
  positive split (total order 26).

A hard symmetric order-22 stress case consists of two copies of graph6
``J?`DAhSMDO?``. General constrained search capped past 30,000,000 nodes
per orientation. The specialized high-first solver found a witness in
100 high states, 4,386 low states and one distinct interface. This is a
single held-out diagnostic, not a global runtime claim. The literal
certificate gives the two label vectors
`[3,24,5,26,4,27,19,9,16,17,10]` and
`[33,32,31,28,29,30,0,7,8,2,1]`; their distinguished bridge has
difference 19 and the high defect set is {2,4}.

`search.cpp` is the general backtracker; `independent.cpp` is the
separate exact balanced algorithm and does not call the general solver.
`batch.cpp` is its stdin batch wrapper. All positive rows are checked by
independent literal label replay, so they require no trust in capped
search or branch ordering. `Tail.lean` checks the tail arithmetic and
the six-slot five-side pattern enumeration. No negative or full-conjecture
claim is made.

## Source-only replay

Run `bash replay_source.sh /absolute/path/to/geng`, using the nauty revision
pinned in the adjacent cubic catalogue packet. Optional second arguments
`small`, `medium`, `equal`, and `diagonal` replay one batch. The source replay chooses the smaller side as high, which is always in
the proved balanced scope, and uses the general solver for the order-20
batch as an independent producer. The verifier reads the chosen sides
independently, recomputes each high-side cut size, and checks literal edge
differences and vertex masks.
It checks the documented existence statement, at least one orientation
per pair. A search cap is never used as evidence of nonexistence. No raw multi-megabyte corpus is in Git.

`lean Tail.lean` verifies the formal arithmetic and five-side classification.
`python3 -I h7_split.py` independently verifies the exact four defect-set
possibilities for the pictured seven-vertex-side stress family with two
vertex-disjoint triangles; it is a different input from the 11+11 stress
case above. `independent.cpp` reproduces the single-graph stress count.

The split-spectrum stress test arose during a public-mathematics critique
with Gemini 4 Neon XHigh. Proofs and certificates were independently
checked; the model was not a source of trusted computations.
