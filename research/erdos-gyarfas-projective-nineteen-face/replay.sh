#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
for x in DISK-CERT.jsonl GLOBAL-CERT.jsonl;do cat DATA/"$x"-*.txt | base64 -d | gzip -dc >"$t/$x";done
cp DATA.sha256 "$t/"
${CXX:-c++} -O3 -std=c++20 wheel-necklace.cpp -o "$t/neck"
${CXX:-c++} -O3 -std=c++20 wheel-verify-small.cpp -o "$t/tiny"
"$t/neck" 12 >"$t/small.log" & a=$!
"$t/tiny" >"$t/independent.log" & b=$!
"${LEAN:-lean}" ExactOrder.lean >"$t/lean.log"
cmp LEAN.log "$t/lean.log"
wait "$a"; wait "$b"
python3 make-profiles.py "$t/small.log" >"$t/REAL.log"
(cd "$t"; sha256sum -c DATA.sha256)
python3 compare-tiny.py "$t/independent.log" "$t/small.log"
python3 verify-atom.py disk "$t/REAL.log" "$t/DISK-CERT.jsonl" >"$t/disk.log"
python3 verify-atom.py global "$t/REAL.log" "$t/GLOBAL-CERT.jsonl" >"$t/global.log"
cmp DISK-REPLAY.log "$t/disk.log"; cmp GLOBAL-REPLAY.log "$t/global.log"
cat "$t/disk.log" "$t/global.log"
echo 'exact FKM profiles reproduced without a stored output table'
