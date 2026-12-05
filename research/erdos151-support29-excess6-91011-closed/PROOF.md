# No selected support-29 core has exceptional degrees 9, 10, and 11

Under the [pinned support-29 ambient/local-sieve hypotheses](https://github.com/derekblair/math-proofs/blob/eb77c6722ffe8bcb69d1424dd7a44ab41a8d5aef/research/erdos151-support29-local-sieve/PROOF.md), there is no selected edge-minimal (3,3)-arrow subgraph with 29 active vertices of F-degree sequence (9,10,11,8^26). Concretely the ambient graph is K4-free of order 62, maximum degree at most 12, and has no thirteen-vertex subset avoiding both triangles and its ambient-lone edges, as used by the pinned local chart reductions. All statuses and degrees here concern the selected core F, not degrees or adjacency of the same vertices in the ambient G. This is an exact computer-assisted result with complete finite replays, not an end-to-end Lean proof or a claim about other profiles, the whole support-29 case, order 62, or Erdős #151.

## Decisive partition of the 64 exact status words

The distinct exceptions 0,1,2 are labeled by increasing F-degree. Positions 01,02,12 have exact F-status 0 absent, 1 low/2 mid/3 high with F-triangle codegree 2/3/4. The immutable first-41 packet (manifest `a42274da4bab7e52694105c85834aa1324a02c1561b31ca275c532aca3353a10`) regenerates the A=6 local atlas and exact permitted reciprocal shapes of ordinary vertices sharing the high-parent pair (10,11); every same-parent adjacency is a reciprocal and no other group can have one. The skeleton inequalities and all path/cycle realizations are independently checked by its `roster.js`. It excludes 38 words before packets and fully completes 000,100,200. Its census deliberately bypasses packet construction and does not itself certify any of the other 26.

The immutable adjacent-pair sidecar `5e2da137e9220db429b4c84b260edef60c715f374daec0a53ea7d7c79cf4d682` finishes its ten still-live adjacent words, then the seven-more sidecar `4de0d03d3620c53417a6afc47adb4a0ead66bcb6ba11f2117b09d6a74cbcda66` finishes seven more. The high-chart projection sidecar `6ce6077b3d7e2ad64a4477866bb866f7dd09953775c0f904d93e5250e3461fac` finishes 020,320,230. For its V9 proof wording only: the three-known-witness guard is during ordinary receiver assignment preview (and typed completion), not needed at every spare-graph recursion. Its actual unchecked spare edge enumeration is conservative.

This final sidecar exhausts exactly the remaining 300,030,330 using the exact upgraded V12 source and written gates (development-v12 manifest `88edd092e33b94915254e4f0c421a5f90f64682a516cc334f3e7b2630b88071e`, source `4ee7ab57c4d76e6dfb161fbb52061d0f939e33b46866b471e4b4b7a4600c2b30`). The code adds only three proved necessary prunings to the existing coverage: exact partial codegree bounds including common-neighbor availability and forbidden K4s; a saturated witness locks remaining source arrows to named receiver seats, with exact forced occupancy when all admissible seats are required; and the opposite-side spare obligation at saturated-parent groups from the difference between lower/upper numbers of incoming arrows. See the pinned development packet's `PRUNING.md` for precise derivations and `codegree-control.js` for a literal independent control. This final run's Fano flag positives pass in both completion modes. The previous projection-specific positive/negative control remains separately replayable.

## Exact final-three receipt

```
status  raw rows  signed words  fixed-E iso  nodes mode 0 / mode 1
300        1,907        57,454        5,673       42,953 /  63,577
030        2,045        81,591       12,626       51,584 /  70,664
330        1,413        55,605       11,487      380,099 / 485,792
total      5,365       194,650       29,786      474,636 / 620,033
```

Both packet modes compare the complete signed key sets before hashing (not just these reported cardinalities or digests). Maximum working order 23; no cap prunes or all-centers-closed terminal in either mode; no candidate survives. The ordered last-three run exited 0 under Node v24.22.3, wall 4m28.885s, user CPU 4m31.900s, sys CPU 4.138s. The bulk branches and independent assembly control are separate from each other, and the packages themselves do not assert an additional fresh monolithic replay.

The cross-packet union control checks all 64 exact words, pair-mode agreement of recorded signed digests and counts, correct logs, and no duplicate or missing word across the stages. Verified totals are 15,503 raw normalized rows, 3,460 chart-compatible skeletons across 26 words, 230,327 full signed words, 35,165 fixed-exception iso representatives, and 486,516/636,046 completion visits, maximum working order 23. All other 38 words fail before packets. Therefore no degree profile of the stated kind exists.

## Portable staged replay

1. Stage each pinned upstream packet in its own directory and run its own `bash replay.sh` under Node v24.22.3. The adjacent and seven-more packets use the first-41 control/roster; the projection-first-three packet uses its own projected control and the same roster.
2. In this final directory stage the development-v12 `control.js`, `codegree-control.js`, `CODEGREE.log`, and first-41 `roster.js`; their SHA-256s are checked by the final wrapper. Run `bash replay-last.sh` (or equivalently `env SKLOG=1 STATUS_SET=300,030,330 node control.js` for the solver).
3. Run the independent cross-packet union against the six verified per-stage receipts, using actual paths:
```sh
node union.js first41/CENSUS.log first41/CLOSED.log adjacent/REPLAY.log seven/REPLAY.log projection/REPLAY.log LAST.log | diff -u UNION.log -
```
Run from the appropriate containing directory or adjust the relative paths. No external dependencies beyond Node and standard Bash/diff/sha256sum; no native compilation or Lean axioms are claimed.
