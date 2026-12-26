#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
for p in RANK SPLIT CONTROL; do
  q=$(printf '%s' "$p" | tr '[:upper:]' '[:lower:]')
  python3 "$q.py" > "$t/$p"
  cmp "$t/$p" "$p.log"
done
echo K5-ADJACENT-HESSIAN-COLD-PASS
