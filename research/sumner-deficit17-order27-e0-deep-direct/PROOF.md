# Order27 zero inward: deeper direct-arm exceptional branches of order10 and11

At order27, marked p has ten ordinary incoming leaves, one reserved outgoing singleton, and t=15 other outward vertices. This packet covers all direct-arm left queue overflows whose offending branch has order at most eleven. It does not cover B12/B13/B14 overflows, grouped cases, the external literal roster, or the full order27 theorem.

In any directed arm of the previously sealed right-pass classifier, an inward branch of order b at depth i consumes b disjoint vertices in addition to the i p-out arm vertices, so b+i≤15. It fits the old unchanged left queue when U_b−b+⌈i/2⌉≤10 (here U_b is a rootless unavoidability cap). For b≤11 the only overflows under 2b−2 are exactly (b,i)=(10,5),(11,3),(11,4). If B10 is universal at 17 and B11 at 19 respectively, the stronger cap makes each of these exact inequalities hold: 17−10+3=10 and 19−11+2=10. This only changes the left cost and leaves the original right-arm witness intact.

## Exact smaller-cap attempts and exceptions

The independent weighted orientation mask enumerates all unsigned skeletons using their centers, tests the signed words under reversal, and emits every surviving oriented unrooted class. A recursive directed spine checker and exact pattern verifier on actual branch host17 or19 independently recheck every residual. Caps through B≤9 are the already sealed full small-branch capacities; the companion mask and verifier derive from the archived exact #234 source. For B11 with at most six leaves use the [previous independently sealed host19 few-leaf suite](https://github.com/derekblair/math-proofs/pull/234), so the new B11 mask checks leaves7…10. Run the companion mask source; it gives:

| branch order | trial cap | leaf counts | mask misses | recursive spine | adaptive success | actual model comparisons | exceptions |
|--:|--:|---|--:|--:|--:|--:|--:|
|10|17|2…9|631|185|444|10,287|2|
|11|19|7…10|443|124|315|13,997|4|

The verified statement is only that all branches except the listed two/four exact reversal keys satisfy the smaller cap, not that either entire order does. The exceptions are carried forward to the original order27 target.

## Exact target expansion of all branch exceptions

For each exceptional unrooted key, expand every branch root and both global orientations and deduplicate exact rooted signed strings (not distinguished labels). This yields eight distinct rooted order10 words and 29 rooted order11 words, including the pure stars. Under b+i=15 the complete marked shape is one p-out arm of length i with that inward branch attached to the last arm vertex and the reserved outgoing singleton, besides the ten p-inleaves. At b11,i3 the arm and branch consume 14 of t=15. The one spare vertex can be an additional outgoing singleton at p or a leaf of either sign attached to one of the three arm vertices; if it were inside the remote branch, that branch would instead have order12, not this case. These are precisely seven extensions per rooted word. There can be no incoming singleton extra at p in this zero-inward-excess row; all ten p-inleaves are already fixed. This exhausts every possible host51 target covered by these depth pairs, independently of which right-first witnesses the old classifier chose.

The companion actual-host check parses each resulting order27 signed p-word, asserts its canonical signed code and ten incoming marks, independently builds the full maximum-forward central pattern families, and searches one budget split with total width51 for each target. Every candidate is verified by reconstructing every core edge, injection, connectedness, attachment and exact exterior deadline. The target check can load the fresh mask output and asserts the exact unresolved fixtures agree before using them.

| (b,i) | actual signed target words | accepted widths | exact model comparisons | open |
|--|--:|--|--:|--:|
|(10,5)|8|7: 8|10,744|0|
|(11,3)|203|4:174, 5:20, 6:9|2,008|0|
|(11,4)|29|6:29|3,132|0|
|Total|240||15,884|0|

Reproduce sequentially with `node mask-and-refine.js > mask.log` then `node outer.js mask.log`. The combined cold log regenerated both smaller-cap residual inputs, checked the exact expansion, and ended SUMNER-D17-N27-HOST51-DEEP-DIRECT-OVERFLOWS-PASS. No remotes modified. The remaining n27 e0 direct debt lies only in B12/B13/B14 remote branches and is deliberately not addressed here.
