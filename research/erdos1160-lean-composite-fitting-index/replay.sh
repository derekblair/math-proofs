#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
prior="$(cd ../erdos1160-lean-prime-fitting-index && pwd)"
(cd "$prior" && sha256sum -c SOURCE.sha256)
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp "$prior"/*.lean "$prior"/replay.sh AuditComposite.lean CompositeFittingComparison.lean "$d"
cd "$d"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
bash replay.sh
lean -o CompositeFittingComparison.olean CompositeFittingComparison.lean
lean AuditComposite.lean
