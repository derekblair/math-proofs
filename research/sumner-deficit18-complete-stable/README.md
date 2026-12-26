# Complete stable deficit 18 from tree order 35

**Theorem.** For every n≥35, let T be an oriented n-vertex tree
with a leaf whose parent is incident to at least n−18 arcs going
opposite to the edge from the parent to that leaf (reverse both
directions if necessary). Every tournament of order 2n−3 contains
an arc-preserving injective copy of T. Exactly **155,109,870,253**
qualifying classes exist at each n≥35 up to isomorphism and global
arc reversal. This is a restricted written and computer-assisted
theorem, not unrestricted Sumner, end-to-end Lean, a result at
n=34, or a literature priority claim.

## Previous cases and exact residual scope

The [stable compressed direct analysis](../sumner-deficit18-stable-compressed-direct/PROOF.md)
establishes the total census, identifies all higher-deficit
predecessor classes, seats the smaller inward partitions, and
certifies centered or direct-arm witnesses on the zero-inward
sector except for exactly 93,114,621 outward words.
The [protected low-score inward theorem](../sumner-deficit18-stable-lone-b17-inward/PROOF.md)
closes the rest of the inward sector. Together these prior results
certify 155,016,755,632 classes. The only unresolved cases for this
argument are in 22 explicit outward branch partitions; the original
leaf-refined solver's exact failure counts by shape are regenerated
here without truncating its display to the largest 15.

For each of the following rows the displayed numbers count only
old direct-test failures, not all trees in the branch partition:

| Outward branch orders (apart from the reserved leaf) | Disjoint new classes | Exact finishing evidence |
|---|---:|---|
| 16 | 15,316,695 | [Grouped and literal](proofs/OUTWARD-16.md) |
| 4+12 | 22,481,610 | [Grouped and literal](proofs/OUTWARD-4-12.md) |
| 6+10 | 15,070,510 | [Grouped, with literal crossover](proofs/OUTWARD-6-10.md) |
| 7+9 | 17,820,404 | [Grouped and independent literal roster census](pair79/PROOF.md) |
| 8+8 | 8,813,701 | [Equal-pair controls](checks/PAIR.log), all grouped |
| Other 17 partitions | 13,611,701 | [Exact shape ledger](checks/OTHER.log), [35 exact literals](checks/LITERAL.log) |
| Total added | **93,114,621** | Zero residual |

## Equal-pair and other-partition verification

Each fixed root type records the branch order, attached leaf count
and proved surplus in its universal seat cap. Given the other
branch types, following one positive arm freezes the other root jobs
as fixed offsets. At each recursion step the test depends only on
the exposed positive child types and a multiset of exterior jobs.
The failed sets can therefore be expanded with exact multiset
coefficients, with each first-level profile weight independently
checked against the scalar no-arm recursion. The hidden inward
forest at each exposed vertex is counted exactly by its mass and
number of attached leaves, and its placement uses a verified upper
bound depending only on those two quantities, not a chosen shape.

When the two order-eight types coincide, equal complete profiles
of weight w give w(w+1)/2 rooted multisets, and unequal profiles
give the product of their counts. The separate Python signed rooted
grammar enumerates all 9,498 order-eight trees, independently
checks the literal direct-arm predicate with fixed opposing caps,
and gives the same 8,813,701 misses. On actual host 67, the
44,850 weighted groups pass h=3…7 with 248,942 exact checks; no
literal fallback for this shape is needed.

For the remaining shapes the same multiset recursion partitions all
13,611,701 words into 15,638 exact weighted groups. Grouped
model checks with actual host 67 and h=3…7 certify 13,611,666.
The only five groups left have partition 4+4+4+4. A separate
literal grammar expands them to 35 different signed trees and
independently tests their original failed direct predicate on each
tree. Exact host-67 literal checks finish 30 at width three, four
at width four and the last at width eight, with 25,172 comparisons
and zero open. The grouped solver and independent median orientation
and negative-cap controls are archived under `assets/root-groups.tar.gz.b64`.

## Stability and non-overlap

At n=35 the normalized p has 17 incoming leaves, its outgoing
reserve, and a pure outward forest of total order 16. Each
accepted certificate uses a particular common split (L,h,R) of
the actual 67-vertex host before seeing the local median pattern;
the core injection may depend on that pattern. For n=35+k
retain R and h and add 2k seats to the left interval. The k
extra p-inleaves add k to one left job and each applicable left
deadline increases by k; every signed prefix or neighbourhood
check remains valid. This is the median-interval extension, not
downward host monotonicity. Rotation and reversal do not create
additional qualifying markings in this sector: any other vertex
has degree at most 16, below 18, and the exact inward degree at
the qualifying center is n−18. A case whose reversal at p would
qualify too could only be the balanced all-singleton case at n=35,
not one of these positive outward-spend residual words (see the
pinned exact predecessor). Each added rooted word therefore
contributes a separate strict reversal class. Adding the 93,114,621
unique certified misses to the prior disjoint result yields the
full stated census. The known complete deficit-17 proof from n≥27
is not an assumption at any lower order of this theorem.

## Reproduce

`node ledger.js` regenerates the pinned untruncated shape census,
checks all 22 disjoint positive shape weights against the case
receipts, and checks exact counts and zero unresolved. It is a
quick ledger audit, not a replacement for the full certificates.

`sh replay-all.sh` verifies hashes, decodes the source tarballs,
and runs every model, literal, and census replay. The archived
sources in `assets/*.b64` are lossless text-armored tarballs:
`base64 -d assets/sole16.tar.gz.b64 | tar xz` in an empty
directory is one example. The computation checks only the stated restricted family.
