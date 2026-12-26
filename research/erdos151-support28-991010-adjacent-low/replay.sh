#!/usr/bin/env bash
set -euo pipefail
here="$(CDPATH= cd -- "$(dirname "$0")" && pwd)"
cd "$here"; sha256sum -c SOURCE.sha256
prior="${PRIOR_DIR:-$here/../erdos151-support28-surplus-two}"
tmp=$(mktemp -d);trap 'rm -rf -- "$tmp"' EXIT
for d in 8 9 10; do node "$prior/atlas28-subcube.js" "$d" > "$tmp/ATLAS-$d.log" & done
wait
(cd "$tmp";sha256sum -c "$here/ATLAS.sha256")
unset MODES NOCOMPLETE STATUS DS
node roster.js | diff -u ROSTER.log -
node coverage.js 32 33 34 35 38 39 42 43 44 45 46 47 62
export HERE="$here" ATLAS="$tmp"
printf '%s\n' 32 33 34 35 38 39 42 43 44 45 46 47 62 | xargs -P "${JOBS:-4}" -I % bash -euo pipefail -c '
f="$1"; low=1; log="$f-low.log"
if [[ "$f" = 32 ]]; then low=0;log=32-full.log; fi
FAMILY="$f" LOW_TENS="$low" node "$HERE/control.js" "$ATLAS" | diff -u "$HERE/logs/$log" -
echo "PASS family $f"
' _ %
