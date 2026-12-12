# Deficit-17 order 28 pure-outward descent

At marked degree d=11 and host 53, the same outward forest has sixteen vertices including the reserved singleton. This proof descends the stable zero-inward-excess evidence and checks the newly tight direct cases explicitly. The exact finite census for all qualifying classes at order28 is 29,261,238,471. This page tracks only zero inward excess.

## Grouped and literal stable residues

The prior extraction classifies exactly 13,909,481 direct-test misses in 49,253 signed rooted profile groups. Every prior grouped certificate uses width at most six. An outward node reachable by a directed path from p has negative child mass M≤10 in a baseline miss, because choosing that path with M≥11 leaves at most three nonreserve right vertices and the right queue succeeds. Deleting five p-leaves gives the width criterion M+h≤14, proved in `sumner-deficit17-zero-finite-transfer.md`. It covers every grouped certificate with M≤8.

The pinned generator can therefore retain just those groups with any positively reachable node of negative mass at least nine. Recursively calculate M(v)=order(v)−1−Σ order(positive children). These include exactly 246 groups, in shapes 15 (56), 4+11 (120), and 5+10 (70). They weigh 5,239,950 rooted words before any intersection with the later literal check. The exact refined group scout changed its D and H to 11 and 53, and its full reconstructed mass check to 28. It accepts all 246 groups in 1,712 verified model comparisons. Accepted weights by width are 4,620,050 at width four and 619,900 at width five. The new search does not inherit a host-63 verdict. Original grouping, negative envelope, central model generator and direct width verifier are unchanged.

The stable literal remainder has 12,536 exact signed words, from shapes 15, 4+11, 5+10 and 6+9. All four component group rosters regenerate exactly from the pinned archive, with group weights verified before canonical expansion. The actual host-53 literal results appear below.

## Large-off-arm jobs in earlier direct successes

If a baseline outward arm p→v1→… has a remote left component B of order b at depth i, b+i≤15 and its sufficient offset cost is U_b−b+ceil(i/2). Under universal caps 2b−2, the only pairs exceeding eleven are (14,1), (13,1), (13,2), (12,3). The stronger capacities 23 for order 13 and 21 for order 12 remove the three overflows with those orders, without changing the right witness. Order 14 is different: even cap 25 leaves cost 12 rather than 11. Here b+i=15 and i=1, so the entire outward forest is the reserve and p→v←root(B14). Apply the [generalized last-three lemma](../sumner-deficit17-positive-finite/PROOF.md) with exact inward mass a=11 and branch cap U14=25=a+b. This handles each nonpure order-14 branch directly at host 53, without appealing to its unchanged queue. The four pure rooted signed forms are among the exact overflow fallbacks below.

The already verified [order-14 host25 theorem](https://github.com/derekblair/math-proofs/blob/aaccecc2db4912cc2c6ecd58e281b3ee28d2409b/research/sumner-order14-host25-complete/README.md) leaves only the pure 14-stars. For orders 12 and 13 the independently verified high-inward few-leaf caps handle at most five and four leaves respectively. The ordinary centered mixed-star embedding gives 2b−3 seats. The intermediate leaf ranges are checked with the existing weighted orientation masks, the recursive spine pass and an exact adaptive width-three through seven replay. The exact finite residuals are seven order-12 and fourteen order-13 nonpure orientations (up to reversal), checked in their completed outer trees below.

Any remaining hard branch is expanded to every rooted type and both signs, modulo duplicate signed rooted words. If b+i=15 it forces exactly the directed prefix of depth i, a single remote inward component, and the outward reserve at p. In the last pair (13,1) one extra vertex can attach as an outgoing singleton at p, or with either sign at v1. It cannot be attached inside B if B is the order-13 exterior component. This exhausts the affected full rooted target words. There are 24 pure-star targets, all checked already in actual host53: widths 3/4/5 in counts 8/12/4, with 132 comparisons and zero unresolved. The few nonpure leftovers have a separate actual host-53 replay after expansion.

No inference is made from a bigger host. This proof uses exact grouped targets and existing verified branch caps, with the latest n≥29 predecessor integrated in [PR #234](https://github.com/derekblair/math-proofs/pull/234).

## Final direct-arm fallback

For order12 and host21, the mask over leaf counts 6 through 10 leaves 10,380 unrooted orientations modulo reversal. The spine replay closes 3,594 and the adaptive replay through width six closes 6,768 in 38,498 model checks. Eleven more pass width seven in 14,773 checks, leaving exactly seven. For order13 and host23, leaf counts 5 through 11 give 85,093 mask leftovers. The spine closes 31,892 and adaptive width six closes 53,157, with 269,658 checks. Width seven accepts thirty more in 40,290 checks, leaving fourteen. The two exact finite residual reports are `cap12-width7.json` and `cap13-width7.json`. These small branch exceptions are handled in the original outer tree, without asserting the uniform sharp cap for those branches.

Use the two patched small atlas sources described in the order28 high-inward note. Run the mask with parameters `12 21 6 10 --residue` and `13 23 5 11 --residue`, pipe each to `refine-cap.js 21` or `refine-cap.js 23` respectively, then send its unresolved rows as NDJSON to `refine-cap-seven.js` with the same target and `--wide`. Some inputs intentionally return a nonempty residual. Run `node overflow-literals.js literal63.js cap12-width7.json cap13-width7.json` with the resulting width-seven reports. The verifier enumerates all branch roots and both signs, including 62 distinct rooted nonpure order-12 words and 140 order-13 words. It also includes every pure star for the corresponding order. All **646** distinct rooted literals passed in the archived
original computation. The supplied pinned cold replay regenerates
them on host 53 and passes **7,444** model checks; it can choose
different median widths from the original search. The published
cold breakdown is:

| Remote order and depth | Exact words | Model checks |
| --- | ---: | ---: |
| 14, 1 | 4 | 16 |
| 13, 2 | 144 | 2,565 |
| 12, 3 | 66 | 2,760 |
| 13, 1 | 432 | 2,103 |
| total | 646 | 7,444 |

Thus the entire direct-arm sector has actual host-53 proofs, along with all centered and refined grouped cases. The separate stable-literal cohort has its own receipt.

## Final host-53 literal ledger

All 12,536 literal words from the four stable residue shapes were independently regenerated and checked in the actual 53-vertex host. The exact widths and counts were:

| Shape | Words | Widths 3, 4, 5, 6, 7 | Pattern comparisons |
| --- | ---: | ---: | ---: |
| 15 | 9,324 | 2,231 / 4,078 / 1,245 / 1,487 / 283 | 582,604 |
| 4+11 | 2,697 | 1,490 / 99 / 644 / 193 / 271 | 399,121 |
| 5+10 | 285 | 0 / 34 / 217 / 10 / 24 | 37,137 |
| 6+9 | 230 | 0 / 170 / 48 / 12 / 0 | 2,792 |
| Total | 12,536 | | 1,021,654 |

No word is open. All widths coincide with the stable histogram, but these runs reconstruct an 11-inleaf order28 target and independently recompute the median-matching split at host 53. Run `node zero-literals.js literal63.js LITERALS.ndjson 28` from the stable source tree with the pinned regenerated literal corpus. Run `node zero-groups.js path/to/extracted-stable-source` for the independent 246 exception-group certificates. Together with the 646 original-arm fallbacks, this is **13,182 exact literal words and 1,029,098 accepted literal comparisons in this cold replay**, plus the separate **1,712** grouped comparisons. These are coverage receipts for the zero-inward row, with no unresolved words. The legacy stable right-pass paths, grouped descent and literal ledger exhaust the normalized raw outward forest universe.
