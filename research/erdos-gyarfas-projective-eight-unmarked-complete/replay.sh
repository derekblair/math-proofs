#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
for p in one two independent-two; do
 (cd "$p"; python3 check.py) >"$d/$p"
 expected="$p/EXACT.log"
 [[ "$p" != two ]] || expected=two/REPLAY.log
 cmp "$expected" "$d/$p"
 cat "$d/$p"
done
if [[ ${1:-} != --local ]]; then
 bash "../erdos-gyarfas-projective-eight-unmarked-partial/replay.sh"
fi
echo PROJECTIVE-EIGHT-UNMARKED-CONTROLS-PASS
