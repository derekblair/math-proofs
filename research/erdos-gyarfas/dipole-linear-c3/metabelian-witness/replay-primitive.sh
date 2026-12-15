#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
c++ -std=c++17 -O3 -Wall -Wextra -Werror primitive-lamp-cert.cpp -o "$tmp/gen"
cd "$tmp"
for k in -3 0 2 3; do
  ./gen "$k" >"summary-$k" 2>"lamp-$k.cert"
  if grep -q 'not covered' "summary-$k"; then cat "summary-$k"; exit 1; fi
done
sha256sum -c "$src/PRIMITIVE.sha256"
python3 "$src/verify_primitive.py"
