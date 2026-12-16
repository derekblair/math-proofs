#!/usr/bin/env sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT HUP INT TERM
cd "$here"
sha256sum -c SHA256SUMS
cp K9-GOOD-SHAPES.tsv K9-SPLIT-PREFIX.tsv "$scratch/"
xz -dc CHUNK-*.tsv.xz > "$scratch/K9-FULL-PREFIX-CERT.tsv"
cd "$scratch"
sha256sum -c "$here/RAW-SHA256"
g++ -O3 -std=c++20 "$here/verify-joint28.cpp" -o verify-joint28
g++ -O3 -std=c++20 "$here/verify-ordinary28.cpp" -o verify-ordinary28
g++ -O3 -std=c++20 "$here/verify-full28.cpp" -o verify-full28
pids=''
for i in 0 1 2 3 4 5; do
  ./verify-joint28 "$i" 6 > "JOINT-$i.log" &
  pids="$pids $!"
done
for pid in $pids; do wait "$pid"; done
for i in 0 1 2 3 4 5; do tail -n 1 "JOINT-$i.log"; done
./verify-ordinary28
./verify-full28
