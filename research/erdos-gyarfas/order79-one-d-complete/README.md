# The order-79 one-defect no-clean core is excluded

Under the earlier no-clean reduction, there is no simple bipartite (36,33,98) core with degrees two or three, girth at least ten and no C16. The zero-line topology test excludes 22 of the 40 remaining word signatures. The other 18 give 20,059 guard-passing partial placements. None can supply its prescribed type-one incidences between cubic points: 17,000 fail an immediate partner-capacity test; 3,059 require exact subset branching. The search completes 44,081 visits and 35,231 tentative link insertions, with zero caps.

Compressed weighted and expanded literal-path verifiers agree on the full counts and topology-stream digest. Eight relaxed controls furnish valid cubic-link assignments when only the new C16 checks are removed, and independent reconstruction finds a C16 in each. This completes the one-defect core, not pure no-clean cases, clean cases, all order 79, or Erdős–Gyárfás. It is not a Lean proof.

Source SHA-256: `b9bcf0201b605a5041e103240d794ef3d507450e49851acd797aa9f6fa34e720`. Extract into `eg79-one-d-frontier-dec05/` with the prior `eg79-two-d-next/one-d-extended.py` and `eg79-three-d-worker/rows.jsonl` alongside it. Run `sha256sum -c COMPLETE.sha256` and `bash replay-complete.sh`. The source-only cold replay agrees for both verifiers.
