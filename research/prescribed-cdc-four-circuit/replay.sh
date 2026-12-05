#!/bin/sh
set -eu
sha256sum -c SHA256SUMS
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cat states-* > "$d/states.txt"
printf '%s\n' '92d930731032481c203d5cfbc219245c15c658c5aa51ca550fbf0dfb8f203ac7  states.txt' > "$d/checksums"
(cd "$d" && sha256sum -c checksums)
c++ -std=c++20 -O3 generate.cpp -o "$d/generate"
c++ -std=c++20 -O3 audit.cpp -o "$d/audit"
"$d/generate" "$d/packed.txt" > "$d/generator.log"
diff -u GENERATOR.log "$d/generator.log"
python3 convert.py "$d/packed.txt" > "$d/generated.txt"
cmp "$d/states.txt" "$d/generated.txt"
"$d/audit" "$d/states.txt" > "$d/audit.log"
diff -u AUDIT.log "$d/audit.log"
