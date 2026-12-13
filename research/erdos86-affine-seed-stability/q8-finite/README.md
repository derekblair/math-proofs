# Finite Q8: moving beyond odd-square constructions

The [latest primary bound](https://arxiv.org/abs/2611.27284v2) is
682 or 683 edges. This checkpoint does not decide which. It is a finite
companion to the asymptotic construction barriers.

[New explicit 682-edge witness](NONODD-682.md): minimum degree five
and twelve even squares. It reaches the known lower bound outside
the odd-square subclass, without deciding the exact maximum. See also the
[connector closure](CONNECTOR-WALK.md) and the [complete finite facet-pool
optimizations](CLUSTER.md).

1. [Analytic defect exclusion](DEFECTS-23.md): any 683-edge square-free Q8
   graph has at least **23 even squares**, not just at least one. It
   uses the 682 odd-square upper bound and a classification of cubical
   square cocycles through weight 21. The code supplies controls, not the
   proof. No Lean or independent review yet.
2. [Exact local optima](RADIUS9.md): each of four published 682-edge
   seeds has no unrestricted improvement after deleting at most ten seed
   edges; all 49 single-vertex gauge variants have no improvement through
   eight deletions. These are local exclusions, not all odd-square optima.
   The original Python replay checks two seeds through six deletions.
3. Splicing two fixed square-free parallel facets reduces exactly to
   finding the largest independent vertex set in their intersection:
   a crossing square is present precisely when its two corresponding
   internal facet edges and both crossing edges are retained. The
   intersection is bipartite, hence its matching number subtracted
   from 128 is the optimum number of crossing edges. The C++ scan
   uses a greedy lower bound on matching size followed by complete
   augmentations where needed; a candidate is returned with its
   independent set. Exhausted all 340,623,360 labelled alignments of
   unordered pairs with repetition in each of two pools separately:
   the 32 facets of the two Q8 seeds, and the first 32 Q7 census
   representatives (all 304 edges). Neither pool gave 683. This is
   not an exhaustive catalogue of Q7 facets. The full public census
   represents a finite search catalogue, not all possible extrema.

## Exact deletion replay

For each missing edge form its three-seed-edge blocking squares.
A given absent edge's blocking triples are disjoint. For a partial
removal set R, a still-disabled addition is viable only if its number
of unhit triples is at most the remaining budget. Each branch enables
one viable addition by deleting one choice per unhit triple. If any
extension is profitable, it either is already witnessed by the number
enabled at R, or it must enable a new addition; otherwise its larger
removal set cannot improve. One of the branches is contained in that
extension. The enabled-plus-viable count also safely cuts a proper
extension when it is at most |R|+1. Memoization skips identical removal
sets, independent of branch history. A negative result is rigorous even
in the relaxation; a positive result would need all 1,792 squares checked.

## Replay

Run from this directory with Python 3.10+ and a C++20 compiler:

    python check_controls.py
    python defect_controls.py
    python exact_radius.py 3 4 5 6
    g++ -O3 -std=c++20 splice.cpp -o splice
    python pack_facets.py | ./splice
    python pack_facets.py --catalogue | ./splice 0 32 32

All eight radius cases in RADIUS6.log were negative. The controls use
literal cube enumeration, including 512 small positive/negative
relaxation replays and 100 facet match/glue checks. The analytic defect
controls cover all 523,776 two-edge Q8 toggles, 65,536 vertex-star subsets
and 1,200 direct parity inspections. No search timeout is used as evidence.

## Sources and license

The source arrays are adapted from Minamo Minamoto's MIT-licensed
[c4free-hypercube](https://github.com/minamominamoto/c4free-hypercube).
See THIRD-PARTY-LICENSE. These inputs are not newly claimed constructions.

- sources.json: the edge arrays of q8_odd_square_682.json (upstream Git
  blob 2d6c66d48cb3e9277fb0d521ca9a0960c1e93611) and q8_A_witness.json
  (c25ed4e330d02571c90e8a188d1fc0b6b86d39e0), in that order.
- orbit-masks.json: the canonical field of q7_orbit_witnesses.json
  (upstream Git blob 02ce7f5c8f1230814efc9c2074b51c689b5ae5d9). The
  reader checks all 180 as literal square-free 304-edge graphs.

[Empty-square exclusions through five](EMPTY6.md) independently narrow the
683-edge branch. The first two steps, [four](EMPTY4.md) and [five](EMPTY5.md),
are analytic; the six-empty bound uses an exact finite replay.
