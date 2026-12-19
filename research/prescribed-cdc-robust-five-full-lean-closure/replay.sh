#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
base="$(realpath ../prescribed-cdc-robust-five)"
term="$(realpath ../prescribed-cdc-robust-five-terminal-lean)"
w="$(mktemp -d)"
trap 'rm -rf "$w"' EXIT
cp -- Closure*.lean "$term"/TerminalSound.lean "$term"/TerminalMain.lean "$term"/PROFILES.sha256 "$w/"
if (( $# > 0 )); then
    cp -- "$1" "$w/profiles.txt"
else
    "${CXX:-c++}" -O3 -std=c++20 "$base/fast.cpp" -o "$w/fast"
    "$w/fast" 10000 "$w/states.txt" 2>&1 | diff -u "$base/FAST.log" -
    (cd "$w"; sha256sum -c "$base/STATES.sha256")
    "${CXX:-c++}" -O3 -std=c++20 "$term/export.cpp" -o "$w/export"
    "$w/export" "$w/states.txt" "$w/profiles.txt" 2>&1 | diff -u "$term/EXPORT.log" -
fi
expected="$(realpath FULL.log)"
axioms="$(realpath AXIOMS.log)"
cd "$w"
sha256sum -c PROFILES.sha256
export LEAN_PATH=".${LEAN_PATH:+:$LEAN_PATH}"
mode="${MODE:-compiled}"
if [[ "$mode" == native ]]; then
    for module in TerminalSound TerminalMain ClosureProofCompute; do
        "${LEAN_BIN:-lean}" -o "$module.olean" -c "$module.c" "$module.lean"
    done
    "${LEANC_BIN:-leanc}" -O3 -shared -fPIC -DLEAN_EXPORTING TerminalSound.c TerminalMain.c ClosureProofCompute.c -o libTripodClosure.so
    if [[ "${BUILD_ONLY:-0}" != 1 ]]; then
        "${LEAN_BIN:-lean}" --load-dynlib=./libTripodClosure.so -o ClosureLiteral.olean ClosureLiteral.lean | diff -u "$axioms" -
        "${LEAN_BIN:-lean}" ClosureImportAudit.lean | diff -u "$axioms" -
    fi
elif [[ "$mode" == compiled ]]; then
    for module in TerminalSound TerminalMain ClosureCompute ClosureCLI; do
        "${LEAN_BIN:-lean}" -o "$module.olean" -c "$module.c" "$module.lean"
    done
    "${LEANC_BIN:-leanc}" -O3 TerminalSound.c TerminalMain.c ClosureCompute.c ClosureCLI.c -o closure
    if [[ "${BUILD_ONLY:-0}" != 1 ]]; then
        ./closure profiles.txt 0 3796 | diff -u "$expected" -
    fi
else
    echo "MODE must be compiled or native" >&2
    exit 2
fi
