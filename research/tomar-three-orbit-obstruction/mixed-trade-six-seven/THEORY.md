# Mixed binary and nonbinary row bounds for Tomar residual completion

The published six-line solver can stop earlier. If a rooted candidate class has q unfilled colors, of which h have more than two possible blocks, then q+h≤7 implies that there are at most two valid completions of that row. The earlier all-binary test is the case h=0. This improves three of the four published six-line terminal bounds. It also gives explicit, complete schedules for all seven-line masks.

## Mixed row proof

A valid row is a partition of the 27 free points, with one original block per eligible color. Two distinct rows agreeing in their fixed prefix must differ in at least four slots. Indeed, choose a changed old block. The new block of its own color is disjoint from it. Each replacement of a different color meets it in at most one point by Steiner linearity. Its three points therefore require three other changed slots.

Suppose three distinct completions share the same fixed prefix. Compare two alternatives to a baseline. Their changed-color sets S and T each have size at least four, so |S∩T|≥8−q. Since q+h≤7, this exceeds h. A color in their intersection thus has at most two choices, so the same replacement block is used in both alternatives. Its three points meet three distinct baseline blocks of different colors, all of which are also changed in both alternatives. Consequently |S∩T|≥4. Among those common changes, all but at most h are binary and hence have the same replacement in both alternatives. The alternatives can therefore differ in at most q−4+h≤3 slots. That contradicts the four-slot lower bound. This proves the mixed row test. With at most three mutable slots, one completion is forced if any exists, regardless of their degrees.

The established binary-cover factorization now applies whenever the mixed test holds. After taking one baseline cover by nine anchored rows, each row has at most one alternate. Its donor dependencies can be switched only in whole closed strongly connected components. Each nontrivial component consumes at least two rows, giving at most sixteen target covers. This factorization depends on the number of candidate rows, not on the degrees of their raw unfilled slots.

## Geometry and total cover counts

Use the established residual degree r(P,Q), the number of missing lines avoiding both colors. Degree-one components are anchored by their forced bijections. Choosing one additional color uses a perfect matching from the anchored rows to its nine blocks. Its left degree is at most the minimum r(P,Q) over fixed colors P. Following that matching, propagate all degree-one connections. Stop at the mixed row test or the at-most-three-slot forced test. Degree-two and degree-three matching factors are at most 16 and 216. The degree-two bound comes from alternating cycles as in the existing proof and the degree-three bound is Brégman. Every printed schedule uses only these two degrees. The plan search also allows higher degrees with exact integer Brégman bounds, but none appears in the reported schedules.

The exact replay constructs all 5616 projective linear transformations, partitions the six- and seven-line masks into their four orbits each, and checks target schedules on representatives. A linear map on line normals has an inverse-transpose action on colors, so the masks, anchors, matching degrees and subsequent shape transport together. The bounds below multiply the target cap by the established shorter terminal. These are upper bounds on full cover combinations, not runtime, recursive-node counts, or attained maxima.

Six missing lines:

| Orbit size | Previous full cap | Mixed-row full cap | Matching degrees |
|---:|---:|---:|:---|
| 468 | 4096 | 4096 | none |
| 78 | 11943936 | 884736 | 2, 3 |
| 936 | 1048576 | 55296 | 3 |
| 234 | 55296 | 4096 | 2 |

Seven missing lines:

| Orbit size | Full cap | Matching degrees for the first target |
|---:|---:|:---|
| 78 | 226492416 | 2, 3 |
| 936 | 226492416 | 3, 2 |
| 468 | 660451885056 | 3, 3, 2 |
| 234 | 48922361856 | 2, 3, 2 |

The largest six-line cap drops by a factor of 13.5; the 936-mask class drops by a factor of about 19. The seven-line ceilings certify exhaustive schedules even though the larger values are too high to call practical on the basis of this proof alone. The runtime of the resulting six/seven wrapper has not been tested on genuine assigned-resolution inputs. No compatible six- or seven-assigned core is supplied.

## Replay and integration

The standalone exact geometry control is `geometry_control.js`. It checks all 1716 masks for each size via exact orbits and prints each representative's selected line, root color, anchored colors, subsequent matching degrees, remaining degrees, tail cap and total cap. It does not require a SAT solver. In the existing code replace the all-binary terminal condition with q+h≤7 and permit the matching-plan search to stop there. Extend the wrapper recursively once for the seven-line schedules. The existing verified shorter cases remain the terminals.

[Published six-line theorem and solver](https://github.com/derekblair/math-proofs/blob/5e361400c31a64c947106dc0c682a5a897acfb67/research/tomar-three-orbit-obstruction/six-missing-residual/README.md). [Tomar's Definitions 3.2–3.3](https://hexagonmath.org/pdf/2611.00389v1). [Brégman’s permanent bound](https://www.mathnet.ru/eng/dan37755).
