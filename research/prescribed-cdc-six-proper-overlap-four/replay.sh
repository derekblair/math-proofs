#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
repo="$(pwd)"
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
L="${LEAN:-lean}"
C="${CXX:-c++}"
if [[ "${FAST_TERMINAL:-0}" != 1 ]]; then
    base="$(realpath ../prescribed-cdc-robust-five)"
    term="$(realpath ../prescribed-cdc-robust-five-terminal-lean)"
    caps="$(realpath ../prescribed-cdc-four-circuit)"
    if (( $# == 2 )); then
        cp -- "$1" "$w/states.txt"
        cp -- "$2" "$w/profiles.txt"
    else
        "$C" -O3 -std=c++20 "$base/fast.cpp" -o "$w/fast"
        "$w/fast" 10000 "$w/states.txt" 2>&1 | diff -u "$base/FAST.log" -
        "$C" -O3 -std=c++20 "$term/export.cpp" -o "$w/export"
        "$w/export" "$w/states.txt" "$w/profiles.txt" 2>&1 | diff -u "$term/EXPORT.log" -
    fi
    (cd "$w"; sha256sum -c "$base/STATES.sha256"; sha256sum -c "$term/PROFILES.sha256")
    cat "$caps"/states-* > "$w/caps.txt"
    (cd "$w"; printf '%s\n' '92d930731032481c203d5cfbc219245c15c658c5aa51ca550fbf0dfb8f203ac7  caps.txt' | sha256sum -c)
    cd "$repo/thin"
    for m in stabcheck endpoints special special_cut4; do
        "$C" -O3 -std=c++20 "$m.cpp" -o "$w/$m"
    done
    "$w/stabcheck" "$w/profiles.txt" | diff -u STABILIZERS.log -
    "$w/endpoints" "$w/profiles.txt" "$w/caps.txt" "$w/endpoints.txt" 2>&1 | diff -u ENDPOINTS.log -
    diff -u ENDPOINTS.txt "$w/endpoints.txt"
    python3 embed.py "$w/endpoints.txt" | diff -u SEEDS.txt -
    "$w/special" "$w/states.txt" SEEDS.txt 10000 "$w/SPECIAL4.txt" 2>&1 | diff -u SPECIAL4.log -
    (cd "$w"; sha256sum -c "$repo/thin/SPECIAL4.sha256")
    "$w/special_cut4" "$w/profiles.txt" "$w/SPECIAL4.txt" SEEDS.txt "$w/ghosts.txt" 2>&1 | diff -u SPECIAL-CUT4.log -
    diff -u GHOSTS4.txt "$w/ghosts.txt"
    cd "$repo/vertical"
    "$C" -O3 -std=c++20 endpoint_v.cpp -o "$w/endpoint_v"
    "$w/endpoint_v" "$w/profiles.txt" - "$w/v.txt" >"$w/disjoint" 2>"$w/v.log"
    diff -u V-ENDPOINTS.txt "$w/v.txt"
    diff -u V-ENDPOINTS.log "$w/v.log"
    test ! -s "$w/disjoint"
fi
cd "$repo/vertical"
python3 verify_v_pair.py V-ENDPOINTS.txt | diff -u V-PAIR-AUDIT.log -
{ "$L" Axis.lean; "$L" Mono.lean; } | diff -u LEAN.log -
cd "$repo/lean-terminal"
"$L" VPair.lean | diff -u V-PAIR-LEAN.log -
