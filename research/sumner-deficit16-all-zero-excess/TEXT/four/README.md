# Sumner deficit 16: completion of the multiple-outward-branch residual

For the zero-incoming-excess n−16 leaf-parent family, these four further
outward multisets (excluding the reserved outgoing singleton) complete
the last multiple-branch proof-residual shapes. All are proved at actual
order 31 into every tournament of order 59 and by stable lift at every
larger n; there is no claim at order 30.

| Shape | Old misses | New direct | Exact adaptive | Model/tree checks |
|---|---:|---:|---:|---:|
| 5+9 | 243,607 | 70,534 | 173,073 | 711,203 |
| 6+8 | 459,168 | 228,429 | 230,739 | 918,497 |
| 7+7 | 399,926 | 266,257 | 133,669 | 526,923 |
| 1+13 | 6,461 | 5,175 | 1,286 | 6,079 |
| **Total** | **1,109,162** | **570,395** | **538,767** | **2,162,702** |

The first three are independently enumerated as signed rooted forest
products: 4,809,329; 4,350,084; and 2,118,711 exact input classes.
Singleton+13 uses a separate C++20 scanner, which generates 1,301
unsigned unrooted skeletons, all orientations and marked roots, and
deduplicates rooted signed words. The exact sharded total is 26,297,238
including the 6,461 old failures. Its own old projected right test
matches the pinned weighted class test; deleting either reserved
singleton as the first step of an old outward arm cannot help if the
old center test fails. Its exact rooted sign words are independently
parsed and checked for distinctness. The low-width scans have 24 and 4
literal misses in 5+9 and 6+8, respectively; every one passes width 6.
No unresolved adaptive case remains.

Combined disjointly with the previous seven-shape packet, this proves
2,019,975 of the prior 2,340,535 zero-incoming-excess raw failures.
At each n≥31, #234's certified lower bound becomes 5,536,263,509 of
5,536,584,069, with at most 320,560 unresolved raw cases, all having one
order-14 outward branch in addition to the reserved singleton.
The result does not assert that those cases are counterexamples.
Other finite-order bounds are unchanged. This is not an unrestricted
Sumner proof, a historical priority claim, or end-to-end Lean proof.

See PROOF-NOTES.md for old same-set matching and all packing inequalities.
The common maximum off-arm branch order is 13: its left width offset
is at most 25, still safely covered by the fifteen terminal p in-leaves.
Run `bash replay.sh`. It regenerates every signed literal and all
adaptive receipts, verifies exact hashes, and requires only Node.js,
Python 3, GNU coreutils and a C++20 compiler. No large generated files
or external dependencies are included.
