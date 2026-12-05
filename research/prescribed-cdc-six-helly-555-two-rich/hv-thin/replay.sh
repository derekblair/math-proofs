#!/usr/bin/env bash
set -euo pipefail
if (( $# != 1 )); then exit 2; fi
profiles=$(realpath "$1")
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
CXX=${CXX:-g++}
for f in generate_h generate_h0v HV555; do
  "$CXX" -O3 -std=c++20 "$f.cpp" -o "$T/$f"
done
"$T/generate_h" "$profiles" - "$T/H" 2>&1 | diff -u H-FAMILY.log -
(cd "$T"; printf '%s  %s\n' '885fa8124c6f9fc0cfeab8054e54c032f60ade2dafb5852f0ec28464ba7d1500' H | sha256sum -c)
"$T/generate_h0v" "$profiles" - "$T/H0V" 2>&1 | diff -u H0V.log -
(cd "$T"; printf '%s  %s\n' '9b79e1a6121809499505f17cf46e14833db841411ceb306e81aa67ec3cdbd015' H0V | sha256sum -c)
for op in H H0V; do
  "$T/HV555" "$profiles" "$T/$op" "$T/$op.ghost" >"$T/$op.log" 2>&1
  test ! -s "$T/$op.ghost"
done
# Trie node traversal counts can differ under tied implementation sort orders.
awk '/^DONE/{print $3,$6,$10,$16,$18}' HV55.log H0V-TERMINAL.log >"$T/expected"
awk '/^DONE/{print $3,$6,$10,$16,$18}' "$T/H.log" "$T/H0V.log" >"$T/actual"
diff -u "$T/expected" "$T/actual"
grep -q '^DONE .* possible 0$' "$T/H.log"
grep -q '^DONE .* possible 0$' "$T/H0V.log"
"${LEAN:-lean}" Mono.lean
{ "${LEAN:-lean}" VVTemplate.lean; "${LEAN:-lean}" Skeleton.lean; } | diff -u NOH-LEAN.log -
"${LEAN:-lean}" FixedAnchors.lean | diff -u ANCHOR-LEAN.log -
