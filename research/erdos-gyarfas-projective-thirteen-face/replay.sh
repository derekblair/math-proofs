#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
${CXX:-c++} -O3 -std=c++20 wheel-bits.cpp -o "$t/bits"
${CXX:-c++} -O3 -std=c++20 wheel-necklaces.cpp -o "$t/necklaces"
"$t/bits" > "$t/bits.log" & a=$!
"$t/necklaces" > "$t/necklaces.log" & b=$!
python3 disk_verify.py > "$t/disk.log"
python3 verify_branch.py > "$t/global.log"
cmp DISK-REPLAY.log "$t/disk.log"
cmp GLOBAL-REPLAY.log "$t/global.log"
cat "$t/disk.log" "$t/global.log"
${LEAN:-lean} ExactOrder.lean > "$t/lean.log"
cmp LEAN.log "$t/lean.log"
wait "$a"; wait "$b"
cat INPUT-*.log > "$t/input.log"
cmp "$t/input.log" "$t/bits.log"
cmp "$t/input.log" "$t/necklaces.log"
echo 'both full wheel tables byte-match'
