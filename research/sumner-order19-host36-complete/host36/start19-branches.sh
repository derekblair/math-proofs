#!/usr/bin/env bash
set -euo pipefail
ORDER19_SOURCE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ORDER19_WORK="$(cd "${1:?order19 scratch path}" && pwd)"
COLD_LOG="${2:?pristine order18 completion log}"
[[ -n "$(grep -Fx 'ORDER18-HOST34 COMPLETE' "$COLD_LOG" || :)" ]] || { echo "n18 cold gate closed"; exit 2; }
export ORDER19_SOURCE ORDER19_WORK
cd "$ORDER19_WORK"
sha256sum --quiet -c INPUTS19.sha256
xargs -n5 -P4 -a SHARDS.tsv bash "$ORDER19_SOURCE/worker19.sh"
