#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
pids=()
for q in 4 6 8 9; do
  (
    c++ -O3 -std=c++17 -Wall -Wextra -Werror -DQUOTIENT="$q" "$src/regular.cpp" -o "scan-$q"
    "./scan-$q" 2 >"summary-$q" 2>"regular-$q.cert"
    if grep -q 'not covered' "summary-$q"; then cat "summary-$q"; exit 1; fi
    python3 "$src/verify-regular.py" "$q"
  ) &
  pids+=("$!")
done
for p in "${pids[@]}"; do wait "$p"; done
sha256sum -c "$src/CERTIFICATES.sha256"
