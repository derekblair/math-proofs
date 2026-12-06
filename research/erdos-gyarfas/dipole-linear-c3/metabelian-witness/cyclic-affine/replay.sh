#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
for item in 1,-3,296,12 1,0,404,3 1,2,5965,6 1,3,5926,9 2,-3,296,12 2,0,667,3 0,-3,5699,12; do
    IFS=, read -r order slope nodes span <<< "$item"
    python3 "$src/cyclic_strip_gen.py" "$order" "$slope" >"generate-$order-$slope.log"
    summary=$(python3 "$src/cyclic_strip_check.py" "$order" "$slope")
    [[ $summary == "$slope $nodes $span "* ]]
    printf 'T^%s=I: %s\n' "$order" "$summary"
done
sha256sum -c "$src/CERTIFICATES.sha256"
