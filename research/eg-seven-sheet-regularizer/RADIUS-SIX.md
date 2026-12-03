# Six-deletion neighborhoods ruled out for both minimum cyclic starters

Take the 238-vertex cyclic seven-sheet K4 starter with weights
`(1,1,2,2,1,29)` and either of the normalized chord gains `(1,1,3)` or `(1,1,5)`. If a simple cubic
completion on these same vertices avoids C4, C8, C16 and C32, then its matching
differs from every simple deck-invariant completion in at least **seven removed
matching edges** (fourteen edges in their symmetric difference).

This strengthens the radius-three search for both starters. It does not address
every completion or the full Erdős–Gyárfás conjecture. No Lean claim.

## Necessary constraints on a reference matching

Let L be a proposed invariant simple completion, and suppose an arbitrary
completion M differs by at most six deletions from L. The deletions must hit
all seven translates of every literal target cycle in L. For this necessary
condition, we may pad a putative deletion set to six edges of L.

A **strict** witness cannot be hit by six deletions from its support; its
whole support is forbidden in L. In the one-cycle strict witnesses, the cycle
uses each of its matching orbits exactly once, so the seven translates use
disjoint matching edges.

A **soft** witness cannot be hit by three deletions. If its entire support
lies in L, at least four of the six deletions must belong to that support.
These demands must hold simultaneously, with one shared deletion set. It is
not enough that each support separately admit four deletions.

## Exact search for the joint demands

In the reference search, activate a soft demand only when its entire support
has been selected. If all active supports share an orbit, this incidence
relaxation does not reject the state. Otherwise every orbit carries at most
two deletions: three deleted edges in that orbit would leave at most three
outside it, violating any active demand not containing that orbit.

Pick a smallest active support and enumerate the multisets of four deletions
it must contain, with at most two occurrences of each orbit. Check whether
two further deletions can meet every active demand. Orbits not in any active
support are represented by a phantom choice, permitted even at an incomplete
search state: any use of this phantom only relaxes the constraints. If no
such six-deletion multiplicity assignment exists, that branch cannot be a
reference matching for a counterexample. No upper bound on actual sheet
choices is needed to reject a branch when even their multiplicities fail.

Run:

~~~sh
bash replay_radius_six.sh
~~~

It reconstructs and independently checks these constraints:

| Gains | Strict unary | Strict binary | Strict larger | Soft unary | Soft binary | Soft larger | Search nodes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| (1,1,3) | 1,139 | 827,767 | 6,986 | 1,812 | 456,841 | 789 | 48,380 |
| (1,1,5) | 1,139 | 828,906 | 1,387 | 1,812 | 459,723 | 284 | 26,153 |

The independent binary checks search only simple paths in the expanded
238-vertex graphs. The Python proof validates every literal unary and larger
cycle, reconstructs its seven translated matching-edge sets, and uses an
independent exact hitting-set check when a counting bound is not enough.
The compressed larger witnesses contain JSONL and are checked after
decompression. The exact reference matching searches exhaust both cases.
