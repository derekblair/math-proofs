#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c INPUTS.sha256 || printf "%s\n" "Raw bytes differ; checking canonical OA digest below."
python3 catalogue_data.py
sha256sum -c OA.sha256
python3 make_inputs.py
python3 gen_nets.py
python3 make_nets.py
for c in fixed quartet independent; do "${CXX:-g++}" -O3 -std=c++20 "$c.cpp" -o "$c"; done
mkdir -p outputs exact2 quads
export JOBS="${JOBS:-4}"
for c in fixed independent; do
  dest=outputs
  if [[ "$c" = independent ]]; then dest=exact2; fi
  export c dest
  find inputs -maxdepth 1 -type f -name '*.TD' -print0 |
    xargs -0 -P "$JOBS" -I '{}' sh -c '"./$c" "$1" > "$dest/${1##*/}.log"' sh '{}'
done
for id in 040-3-4 041-3-4 266-3-0 294-3-4 295-3-4; do
  ./quartet "inputs/$id.TD" > "quads/$id.TD.log"
done
python3 audit.py
