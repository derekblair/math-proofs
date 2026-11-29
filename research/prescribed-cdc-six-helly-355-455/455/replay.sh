#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
profiles="$(realpath "${1:?exact ordinary profile input required}")"
small4="$(realpath "${2:?exact four-mark input required}")"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
CXX=${CXX:-g++}
for f in VV455 INDEX455 bkc455 trace455 root455; do
  "$CXX" -O3 -std=c++20 "$f.cpp" -o "$T/$f"
done
python3 count_small4.py "$small4" "$T/sandwich"
diff -u SANDWICH.txt "$T/sandwich"
python3 full_small_for_index.py "$small4" "$T/small-full"
printf '%s  %s\n' '43958db0dda3e10042eddbbdd868a4ac5b79fcf1961f0a7c15be5994017d9005' "$T/small-full" | sha256sum -c
python3 SMALLVV.py "$small4" "$T/small-vv"
diff -u SMALLVV-4.txt "$T/small-vv"
"$T/VV455" "$profiles" "$T/small-vv" "$T/vv-ghost" 2>&1 | diff -u VV455.log -
test ! -s "$T/vv-ghost"
"$T/INDEX455" "$profiles" "$T/small-full" > "$T/index" 2>&1
awk '/^DONE/{print $3,$5,$12,$15,$17}' INDEX-FULL.log >"$T/expected"
awk '/^DONE/{print $3,$5,$12,$15,$17}' "$T/index" >"$T/real"
diff -u "$T/expected" "$T/real"
grep -q '^DONE .* possible 0$' "$T/index"
"$T/bkc455" "$profiles" "$T/sandwich" "$T/ghosts" >"$T/back" 2>&1
diff -u ONEH-GHOSTS.txt "$T/ghosts"
grep -q '^DONE states 41775 .* cut root 0 adv 1 states 1$' "$T/back"
"$T/trace455" "$profiles" "$T/sandwich" "$T/roots" "$T/ghosts" >"$T/trace" 2>&1
diff -u TRACE-ROOTS.txt "$T/roots"
grep -q '^REFINEMENT DONE births 1 queued 3 actual joins 4 .* roots 1$' "$T/trace"
"$T/root455" "$profiles" "$T/small-full" "$T/roots" "$T/final" "$T/literal" 2>&1 | diff -u ROOT-2.log -
test ! -s "$T/final"
diff -u <(sort ROOT-LITERAL.txt) <(sort "$T/literal")
python3 root_literal_audit.py "$T/literal" | diff -u ROOT-LITERAL.log -
{ "${LEAN:-lean}" VVTemplate.lean; "${LEAN:-lean}" Skeleton.lean; } | diff -u NOH-LEAN.log -
"${LEAN:-lean}" ReverseCut.lean | diff -u ReverseLean.log -
