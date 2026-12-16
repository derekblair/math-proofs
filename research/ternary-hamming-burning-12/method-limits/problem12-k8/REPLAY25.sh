#!/usr/bin/env sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT HUP INT TERM
cd "$here"
sha256sum -c SHA256SUMS
cp K8-GOOD-SHAPES.tsv K8-SPLIT-PREFIX.tsv "$scratch/"
gzip -dc CHUNK-*.tsv.gz > "$scratch/K8-FULL-PREFIX-CERT.tsv"
cd "$scratch"
sha256sum -c "$here/RAW-SHA256"
g++ -O3 -std=c++20 "$here/verify-joint25.cpp" -o verify-joint25
g++ -O3 -std=c++20 "$here/verify-profile-feasibility.cpp" -o verify-ordinary25
g++ -O3 -std=c++20 "$here/verify-full25.cpp" -o verify-full25
pids=''
for i in 0 1 2 3 4 5; do
  ./verify-joint25 "$i" 6 > "JOINT-$i.log" &
  pids="$pids $!"
done
for pid in $pids; do wait "$pid"; done
for i in 0 1 2 3 4 5; do tail -n 1 "JOINT-$i.log"; done
./verify-ordinary25
./verify-full25
