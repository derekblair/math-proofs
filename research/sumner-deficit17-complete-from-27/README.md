# Complete deficit-17 bridge at order 27 and host 51

Every oriented 27-vertex tree with a leaf whose parent has at least ten incident arcs opposite to that leaf edge embeds in every 51-vertex tournament. Together with the [previous complete deficit-17 theorem at n≥28](https://github.com/derekblair/math-proofs/pull/234), this gives the restricted cutoff at every n≥27. It uses written proofs and exact finite arithmetic and model checks. The accompanying packet records a fresh cold audit of the full finite bridge. The result is not unrestricted Sumner or end-to-end Lean verification.

## Positive inward excess

Normalize a marked p with ten incoming jobs and a reserved outward singleton. The total excess is fifteen. If the inward excess e is positive and its original forest packs into exactly 10+e compatible seats, replace that forest by 10+e inward p-leaves and invoke the same-order deficit-16 theorem. Restore each original branch in those same compatible seats. There are 656 incoming size partitions with largest order at most fifteen and e>0. Nine fail the ordinary sorted prefix capacity, but the degree-deficit and protected low-block arguments in the alternative positive inward proof handle all nine. The affected row with a five-leaf B15 uses an exact degree-budget choice among all suitable hub scores. The lone B16 is handled by a count of nonroot source/sink leaves and the same degree choice. The last four-leaf case reduces to two exact smaller branch shapes. Their full reconstruction gives eight exact host-51 literals, all passed with 24 comparisons. These phases cover the entire positive sector. For the positive sector use the [independently integrated positive proof](../sumner-deficit17-order27-positive/PROOF.md), which proves the same theorem by protected score inventories and does not depend on the alternative fallback route just described.

## Direct zero-inward-excess paths

The pinned stable right-sided scan gives 78,185,232 centered words and 999,616,363 further direct positive-arm words, leaving 13,909,481 rooted words in 49,253 exact groups. The right check is independent of n. At d=10 a conservative left bound has nine possible pairs (b,i) for remote order and depth. The new maximum-score and cross-arc argument in [DIRECT-ARMS.md](DIRECT-ARMS.md) covers all maximal pairs b+i=15 for i≤5, and the extra one-vertex B13 case at depth one. It uses the verified sharp order14/25 nonpure cap where required. The largest possible exception at host maximum indegree 26 is handled by changing the maximum vertex using its forced regular five-vertex group. The remaining remote jobs use the verified caps B12/21 and B11/19 except for precisely isolated branch orientations. They expand over every root and both signs, adding every legal outer extra attachment. Replaying all 1,329 normalized outer words at host51 closes them in 7,454 exact comparisons. This includes four pure B14 stars. Thus every old direct word has an actual smaller-host proof. As a diagnostic, the old uniform grouped left queue by itself would have left 429,651,982 of these old right passes uncertified. The large score repair removes that entire extra burden. [Pinned stable source](https://github.com/derekblair/math-proofs/tree/d69fa8636d697f8ac7052eac9fee4d2c34e565db/research/sumner-deficit17-stable-zero-excess)

## The stable groups and exact host-51 literal residue

Each old grouped certificate uses a central block of width h≤6. At any positively reachable node in an old direct miss, the attached negative mass is M≤10. If M≥11, traverse the positive path stopping there. At most three nonreserve right vertices remain, every right job has surplus at most one, and the reserve gives the necessary extra seat. This would have been an old direct pass. The median offset inequality from the audited finite transfer permits deletion of six left p-leaves when M+h≤13. In particular all M≤7 groups descend uniformly. The remaining 1,044 profiles, raw weight 7,856,466, regenerated from the pinned source and passed the actual host51 refined group scout. It independently checked 7,556 median patterns. The width-four and width-five weights were 6,733,208 and 1,123,258. Run `groups51.js` as documented below. The independent `GROUP-PARTITION.js` verifies exact keys/weights and no overlap among 47,954 downward-transferred groups (6,040,479 total weight), 1,044 fresh grouped checks and 255 literal groups, all 49,253 profiles summing to 13,909,481.

The entire old 12,536-literal residue was independently regenerated using signed profiles and exact group weights, then checked afresh in actual host51. The four shapes have the following receipts:

| Shape | Words | Exact comparisons | Open |
| --- | ---: | ---: | ---: |
| 15 | 9,324 | 582,604 | 0 |
| 4+11 | 2,697 | 399,121 | 0 |
| 5+10 | 285 | 37,137 | 0 |
| 6+9 | 230 | 2,792 | 0 |
| Total | 12,536 | 1,021,654 | 0 |

Use `node literals51.js literal63.js LITERALS.ndjson 27` from the pinned solver and regenerated exact cohort. Every word reconstructs the order-27 marked tree with precisely ten p-inleaves. The actual comparison totals coincide with the previous host receipts because the accepted minimum widths happen to agree. They were not transferred by downward host monotonicity.

## Exact signed-orbit correction

The raw strict coefficient is 23,724,665,731. There are 37,023 inadmissible slot words, 8,614 higher-cutoff overlaps and 20,636 additional strict repetitions at this finite threshold. This leaves **23,724,599,458** newly strict reversal classes. Add the already verified 5,536,582,331 deficit-16 classes at order27 for **29,261,181,789** total. Both the original full degree-colored Prüfer computation and the independent pruned marking version reproduce these corrections and the order-28 regression. They are `census.js` and `census-fast.js`. Each does exact signed isomorphism comparisons. The fast version considers only genuine eligible centers in the two-center phase and canonicalizes by the intrinsic qualifying set. This proof exhausts the normalized raw shape universe before its reversal corrections.

## Reproduce

Prepare the pinned zero-inward predecessor using its archived source and exact output list. Its large data are not duplicated here. Run:

    sha256sum -c SOURCE.sha256
    sh replay.sh /path/to/pinned-predecessor-output

The first census can take longer than the other stages. The supplied
contents hashes lock all five solver/data inputs and the three source
receipts for the independent partition audit. B12's seven fallback
classes equal the original order-28 cold replay; B11's three nonpure
fallback classes equal the order-27 independent deep-arm replay after
excluding its pure star. Those two finite branch caps are not claimed
for the exceptional rows; the direct arm targets are checked instead.
