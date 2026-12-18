# Host34 order18, twelve leaves

The exact skeleton inventory is 4,433; all 21,619,872 grouped sign labels were checked. Gamma closes 7,787,393; direct median queues close 12,135,512, leaving 1,696,967. Score infeasibility closes 781,408 and greedy score repair 830,715. The 84,844 remaining labels give 77,703 normalized reversal classes; 77,696 embed via deterministic widths 3–6, comprising 401,964 independent exact model checks. The seven surviving literal rows are in M34-L12-adaptive-open.ndjson. All close by the score-supported greedy heart/Hall criterion in HEART-HALL-PROOF.md; the independent Python witness log gives every row's chosen root role and tested job-type subsets. Thus all 19,049,217 reversal classes at L12 are covered.

Replay coarse and adaptive:
  bash replay-stratum.sh 12 6
  python3 check-replay-ledger.py 12
  python3 hall-heart.py 12 M34-L12-adaptive-open.ndjson require
The second command reports seven model-search opens; the third closes all seven. These are not actual counterexamples. The independent Euler-product and graph-center shape checks verify census/underlying assumption; the unchanged order17 model kernel is not formalized in Lean.
