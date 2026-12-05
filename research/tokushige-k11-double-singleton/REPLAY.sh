#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
p=../tokushige-k11-joint-fibers
q=../tokushige-k11-size-two-three-mergers
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
python3 "$p/known.py" "$p/conditional-shapes.tsv" "$p/SAFE-NEW.tsv" > "$build/known.log"
if [[ "${1:-}" == "--full" ]]; then
  node double.js "$build/known.log" "$p/NEW.log" full | sed '/^SCOPE/d' > "$build/recomputed"
  cat ledger-0.tsv ledger-400.tsv | grep '^[0-9]' | cut -f1-11 | diff -u - "$build/recomputed"
else
  node double.js "$build/known.log" "$p/NEW.log" pilot | sed '/^SCOPE/d' > "$build/recomputed"
  sed -n '1,12p' ledger-0.tsv | cut -f1-11 | diff -u - "$build/recomputed"
fi
cat double.js literal-append.js > "$build/literal.js"
node "$build/literal.js" "$build/known.log" "$p/NEW.log" pilot 0 1 > "$build/literal"
grep -F -q '64692' "$build/literal"
node overlap.js "$build/known.log" "$p/NEW.log" "$q/GROUP23-SCOPE.log" ledger-0.tsv ledger-400.tsv | diff -u EXPECTED-OVERLAP.log -
