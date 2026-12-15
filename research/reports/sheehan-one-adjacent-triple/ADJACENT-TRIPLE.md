# One adjacency already defeats three prescribed edges

Consider the edge-disjoint union of the two seven-vertex Hamilton cycles

    red  = (0,1,2,3,4,5,6)
    blue = (0,3,1,6,4,2,5).

The three red edges 01, 12, and 45 are contained in exactly one Hamilton
cycle, the displayed red one. There is exactly one pair of marks sharing
a vertex. Every pair of the three marks is contained in a different
Hamilton cycle as well, as also follows from [Thomason's two-edge
decomposition parity](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf).
This witness says nothing against three pairwise disjoint marks,
and is not a counterexample to Sheehan's conjecture.

There are 23 Hamilton cycles in the union. The numbers containing
the remaining two marks after dropping 01, 12, or 45, respectively,
are 6, 5, and 3. Seven vertices is minimum for the pattern of exactly one
adjacent pair. On five vertices, packing three consecutive marks (two
adjacent pairs) already suffices for uniqueness: the marked path in K5
omits a single vertex, through which the only closing segment must run.

## Verification

[Lean](MarkedAdjacency.lean) counts **all** cyclic listings of the
seven-vertex union, without a start or orientation restriction.
It checks that exactly 14 listings contain all three marks and that
all 14 give the red edge set. The recursion's completeness lemma
and `witnessEdgeEquality` show that every eligible listing containing
the marks has exactly the red edges on the vertex set. The input
cycles' spanning property, edge-disjointness and the red marks are
checked separately. Lean also verifies the full seven-vertex count
and checks the complete order-5 and order-6 finite enumerators.

The independent Python implementation enumerates literal cyclic
permutations on 5, 6, and 7 vertices, anchoring vertex 0 and discarding
the reverse duplicate. It exhausts all disjoint blue cycles with
the natural red cycle. Dihedral relabeling of the red cycle suffices
to test one representative per mark pattern because all labeled
blue cycles are tested for each representative. Exactly one adjacent
pair is imposed. Run `python3 replay-adjacent.py`.

| n | Blue cycles | Mark orbits | Trials | Singleton cycles |
|---|---:|---:|---:|---:|
| 5 | 1 | 1 | 1 | 0 |
| 6 | 3 | 1 | 3 | 0 |
| 7 | 23 | 2 | 46 | 2 |

The two order-7 presentations use the same mark orbit
and are exchanged by the reflection x → 2−x mod 7 of the red cycle,
which preserves all three marks as a set. Thus there is one minimum
marked presentation up to dihedral relabeling. The lower-order enumeration has a second kernel-checked arithmetic
implementation. The reduction from arbitrary presentations to rooted
orders and the full order-7 isomorphism classification are written and
checked by Python, not fully formalized in Lean. No publication priority is asserted.
