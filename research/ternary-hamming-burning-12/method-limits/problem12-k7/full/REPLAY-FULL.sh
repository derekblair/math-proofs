#!/usr/bin/env sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT HUP INT TERM
cd "$here"
sha256sum -c FULL-SHA256SUMS
(cd "$here/../balanced-profiles"; sha256sum -c GOOD-PROFILES-SHA256SUMS; node verify-balanced-shapes.js GOOD-BALANCED-SHAPES.tsv)
(cd "$here/../joint-colors"; sha256sum -c JOINT-SHA256SUMS)
cp "$here/../joint-colors/TWO-COLOR-PLUS-ONE-COLOR-SHAPES.tsv" "$scratch/"
gzip -dc FULL-00.tsv.gz FULL-01.tsv.gz > "$scratch/FULL-PREFIX-CERT.tsv"
cd "$scratch"
sha256sum -c "$here/FULL-RAW-SHA256"
g++ -O3 -std=c++20 "$here/../joint-colors/verify-joint.cpp" -o verify-joint
g++ -O3 -std=c++20 "$here/../joint-colors/verify-joint-profiles.cpp" -o verify-joint-profiles
g++ -O3 -std=c++20 "$here/verify-full-prefix.cpp" -o verify-full-prefix
cp "$here/../joint-colors/GOOD-JOINT-SHAPES.tsv" .
./verify-joint > JOINT-REPLAY.log
tail -n 1 JOINT-REPLAY.log
./verify-joint-profiles
./verify-full-prefix
