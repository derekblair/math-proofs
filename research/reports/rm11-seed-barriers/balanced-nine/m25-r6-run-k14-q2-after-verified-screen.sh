#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
K=14;Q=2;base=tree/case-6-0.base; j=k14-q2-generic-jobs.tsv
a=k14-q2-mode-separators-lp.tsv; b=k14-q2-mode-lattice.tsv
python3 audit-rank-six-mode-separation.py "$K" "$base" "$j" check "$a"
python3 audit-rank-six-mode-separation.py "$K" "$base" "$j" check-lattice "$b"
python3 filter-certified-rank-six-modes.py "$K" "$Q" "$j" "$a" "$b" >k14-q2-unexcluded-modes.tsv.part
mv k14-q2-unexcluded-modes.tsv.part k14-q2-unexcluded-modes.tsv
[[ $(wc -l <k14-q2-unexcluded-modes.tsv) == 128 ]]
JOBS_PATH=k14-q2-unexcluded-modes.tsv bash run-rank-six-quota-sealed-subset.sh "$K" "$Q" 128
