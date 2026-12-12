#!/usr/bin/env bash
set -euo pipefail
ORDER19_SOURCE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
primary="$(cd "${1:?primary data}" && pwd)"
mkdir -p "${2:?fresh cold data}"; ORDER19_WORK="$(cd "$2" && pwd)"
[[ "$primary" != "$ORDER19_WORK" ]]
export ORDER19_SOURCE ORDER19_WORK
cd "$ORDER19_WORK"
node "$ORDER19_SOURCE/inventory19-full.js" > INVENTORY.log
python3 "$ORDER19_SOURCE/make-shards19.py" "$ORDER19_SOURCE/CENSUS19.log" 2000 > SHAPES-CONTROL.log
sha256sum --quiet -c "$primary/INPUTS19.sha256"
mkdir -p runs
xargs -n5 -P4 -a SHARDS.tsv bash "$ORDER19_SOURCE/worker19-cold.sh"
for d in runs/*.deferred; do
 [[ -f "$d" ]] || continue
 stem="${d##*/}"; stem="${stem#L}"; stem="${stem%.deferred}"
 l="${stem%-*}"; a="${stem#*-}"
 bash "$ORDER19_SOURCE/resolve-deferred19.sh" "$ORDER19_WORK" "$l" "$a" adaptive19-cold.js
done
python3 "$ORDER19_SOURCE/verify19-prefix.py" "$ORDER19_WORK" > VERIFIED-PREFIX.log
grep -Fxq 'PREFIX36 THROUGH WIDTH6 VERIFIED' VERIFIED-PREFIX.log
python3 "$ORDER19_SOURCE/compare19-cold.py" "$primary" "$ORDER19_WORK"
