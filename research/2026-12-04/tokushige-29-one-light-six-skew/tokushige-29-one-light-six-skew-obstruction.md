# Tokushige length 29: one light pair and exactly six skew heavy margins

Bounded, exact exclusion of this one irreducible five-row length-29 tranche: one light ordered margin L=(9,10,10), six nonzero-heavy margins P/N, and three zero-heavy margins Z in the zero-row-sum gauge. This does not classify other light or skew strata, nor claim Lean verification.

## Scope and independent orbit count

Phase codes (0,1,2,3) are Z,P,N,L. Signed row permutations negate each heavy phase under edge orientation reversal and global sign negates all heavy phases. L stays fixed. Exact orbit marking yields 248 distinct orbits covering 53,760 raw patterns. Weighted Burnside independently confirms this number: the factor on a signed edge cycle of length d is 1+l^d with an extra 2z^d precisely when the sign product is positive. Coefficient l^1 z^6 sums 58,200 over the 120 sign-plus permutations and 1,320 over the 120 sign-minus ones. Thus 59,520/240=248. Independent source tokushige-29-one-light-six-skew-burnside.js SHA a4b92d94791b8b65e5eafb03e97a167f06e6cacb7f5f8877d4b0665995ad3cb1.

## Exact local and witness controls

Use the prior exhaustive four-row size-11 atlas of 72 weighted templates times 27 relative translations for each heavy affine fiber. The light pair has a prescribed ambient margin but no 11-fiber domain. Any two distinct heavy equations share exactly nine normalized raw types, and all nine counts must match. For touching edges oriented out of their common row, the centered differences U,V and outward heavy phases a,b give signed third difference V-U+b-a. This prescribes the exact cyclic diagonal of the joint table along with the exact two axis margins. Each of the 36 used ordered first-row/first-column compatibility sets was independently regenerated with a different enumerator (first row, first column and center cell rather than first two rows) and checked for set equality. Each phase also checks root indexed overlap filtering against whole-domain literal filtering, including order.

Every overflow union and every neutral marked block is emitted in the run log, with direct arithmetic verification on the spot. The standalone witness audit rechecks all recorded counts from the frozen export. A focused replay of **every** exceptional phase exports the selected unions for literal neutral witnesses, verifies each selected position indexes its reported type, and independently obtains all five ordered (2,2,2) hue triples using base-three strings. All five overflow unions appear in full with independently recounted offending bins, copied from the branch replay. Literal assigned-union audit tokushige-29-one-light-six-skew-literal-branch-audit.json SHA 833d2f1780d96a1c53c8d83383d36eb819b9b46d3b760f2074dc2600cfe8f2e9, 4462 bytes. Separate witness audit tokushige-29-one-light-six-skew-witness-audit.js SHA e252596c20657adb9fba6d5cf0c59163da5ce7fcd45807d7e80e310f94210436; exact .log SHA 1dac0d90be90cab484c3e34e3e156d4f3a99f9707ce603a1d255734e2dd05c19. It reports 15 neutral, 5 overflow, unresolved=[].

## Exact dispositions

Fixed caps per orbit: 2,500 visits and 12,000 proposals. Observed maxima 978 and 3,976. Total 56,772 visited states, 566,307 proposals, 509,535 empty future-domain failures. Only twenty visited branches reached depth two, in thirteen phase orbits; each is rejected by a checked literal neutral six (fifteen branches) or ambient-margin overflow (five). All other visited branches are at depth one. There were no capped runs, terminals, or uncovered-tail searches. Explicit unresolved=[]. The correct conclusion remains this single margin tranche only.

## Replay

Run Node with tokushige-29-one-light-six-skew-control.js and the frozen 72-template four-row length-11 atlas; optional lo,hi select a zero-based half-open range within this tranche. Raw atlas note SHA c28ea2ecd3949100b5246bf5afa24d3d34253fa7e476d8cd4558d97f0394156b; compact JSON without final LF SHA 7cd191d0c3c15bc632cd10d8d853a25a59d6528522374400366886da27333b77. Actual V8 replay used durable contiguous ranges [0,7), ... [238,245), [245,248) under tokushige-29-one-light-six-skew-batches. Merger tokushige-29-one-light-batch-merge.js SHA e8eb45c5e67af5f02c46b9e25046ff29862107a35118efa18fa55966f7d8c0b1 checks complete disjoint ranges, unique phase codes, one L/six P-or-N shape and unresolved roster. Main source SHA 536e300a09bfdf3120c93107a4e8346a78327ed30fcf6aff696669a918728a36; merged output 68764 bytes SHA 3a697f46c3d08043ed66951b38149128d334f2a20ca7df018aab1cfe0e8e55fb. Concatenate these frozen exact bytes without separators:

- tokushige-29-one-light-six-skew-control-part0.log: SHA d2a46402ab5d0a4137ca4ea4d4186462af1d42ad76e335c1f82067a9b221945b, 20000 bytes.
- tokushige-29-one-light-six-skew-control-part1.log: SHA 8bdbbf1e82f1fbf4a168ca8971ba3a276ea1391df5e91d30de0cfc233430dd52, 20000 bytes.
- tokushige-29-one-light-six-skew-control-part2.log: SHA ff1ac622df726729ccedb3049c642a2b8ec064bd65dfc2b411f0b84ac30b545b, 20000 bytes.
- tokushige-29-one-light-six-skew-control-part3.log: SHA 7e98280495b98b42bf1ee264aed15fe090323c95c484c0e613fcc2a48e60a13f, 8764 bytes.
