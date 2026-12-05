#!/usr/bin/env bash
set -euo pipefail
N20_SOURCE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
N20_WORK="$(cd "${1:?prepared data}" && pwd)"
N20_MODE="${2:-batch}"
[[ "$N20_MODE" == batch || "$N20_MODE" == cold ]]
w="${N20_WORKERS:-4}"
[[ "$w" =~ ^[1-4]$ ]] || { echo 'shard workers must be 1..4';exit 4; }
cd "$N20_SOURCE"
sha256sum --quiet -c SOURCE.sha256
sha256sum --quiet -c BINS.sha256
N20_REV="$(sha256sum SOURCE.sha256 | cut -d' ' -f1)"
N20_DEADLINE="$(( $(date +%s) + 5400 ))"
export N20_SOURCE N20_WORK N20_MODE N20_REV N20_DEADLINE
cd "$N20_WORK"
[[ "$(df -Pk . | awk 'NR==2{print $4}')" -ge 3145728 ]]
sha256sum --quiet -c INPUTS20.sha256
python3 "$N20_SOURCE/check-roster20.py" "$N20_SOURCE/CENSUS20-GROUPED.log" > ROSTER-LAUNCH-CHECK.log
cmp ROSTER-CHECK.log ROSTER-LAUNCH-CHECK.log
timeout 5400s xargs -n5 -P"$w" -a SHARDS.tsv bash "$N20_SOURCE/worker20.sh"
