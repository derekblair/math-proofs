#!/usr/bin/env sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT HUP INT TERM
cd "$here"
sha256sum -c SHA256SUMS
cp K10-GOOD-SHAPES.tsv K10-SPLIT-PREFIX.tsv "$scratch/"
xz -dc CHUNK-*.tsv.xz > "$scratch/K10-FULL-PREFIX-CERT.tsv"
cd "$scratch"
sha256sum -c "$here/RAW-SHA256"
g++ -O3 -std=c++20 "$here/verify-joint31.cpp" -o verify-joint31
g++ -O3 -std=c++20 "$here/verify-ordinary31.cpp" -o verify-ordinary31
g++ -O3 -std=c++20 "$here/verify-full31.cpp" -o verify-full31
pids=''
for i in 0 1 2 3 4 5; do
  ./verify-joint31 "$i" 6 > "JOINT-$i.log" &
  pids="$pids $!"
done
for pid in $pids; do wait "$pid"; done
for i in 0 1 2 3 4 5; do tail -n 1 "JOINT-$i.log"; done
./verify-ordinary31
./verify-full31
