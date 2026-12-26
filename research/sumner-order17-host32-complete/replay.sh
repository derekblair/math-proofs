#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"; src="$PWD"
if [ "${1:-}" = "--regenerate-skeletons" ]; then
  W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
  cp dump-sk.js dump16.js census16.js SK.sha256 "$W"/
  cd "$W"
  node dump-sk.js
  sha256sum -c SK.sha256
  mkdir order16; cp dump16.js census16.js order16/
  cd order16; node dump16.js; node census16.js | diff - "$src/CENSUS16.log"
  echo ORDER17-SOURCE-SKELETON-AND-ORDER16-CENSUS-PASS
  exit 0
fi
rosterready=1
for x in $(seq 2 16); do [ -s "SK$x.txt" ] || rosterready=0; done
if [ "$rosterready" = 0 ]; then
  W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
  cp -a . "$W"/
  cd "$W"
  if [ -n "${SUMNER_ROSTER_DIR:-}" ]; then
    for x in $(seq 2 16); do cp "$SUMNER_ROSTER_DIR/SK$x.txt" .; done
  else
    node dump-sk.js
  fi
  sha256sum -c SK.sha256
  bash replay.sh "$@"
  exit 0
fi
sha256sum -c SK.sha256 >/dev/null
if [ "${1:-}" = "--leaf" ]; then
  l="${2:-}"; [[ "$l" =~ ^([2-9]|1[0-6])$ ]]
  if [ "$l" -le 6 ] || [ "$l" = 16 ];then
    printf 'Leaf %s: analytic, see PROOF.md and CAPS.md.\n' "$l"; exit 0
  fi
  W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
  cp *.js *.cpp "SK$l.txt" "$W"/
  cd "$W"
  if [ "$l" = 7 ]; then
    node anti32.js > ANTI32.log
  else
    n=$(wc -l < "SK$l.txt")
    g++ -std=c++20 -O3 -DLEAF_COUNT="$l" leaf-stratum.cpp -o leaf-stratum
    ./leaf-stratum "SK$l.txt" 32 "$n" >"M32-L$l-RESIDUE.txt" 2>"M32-L$l.log"
    if [ "$l" = 8 ]; then
      for j in $(seq 0 15); do
        p="M32-L8-S$j"
        awk -v j="$j" '$1%16 == j' M32-L8-RESIDUE.txt >"$p.in"
        MAX=6 IN="$p.in" OUT="$p-H6-OPEN.ndjson" node adaptive-stratum.js >"$p-H6.log"
        python3 "$src/make-width-input.py" "$p-H6-OPEN.ndjson" >"$p-H7.in"
        if [ -s "$p-H7.in" ]; then
          MAX=7 WIDTHS=7 IN="$p-H7.in" OUT="$p-H7-OPEN.ndjson" node adaptive-stratum.js >"$p-H7.log"
        else
          : >"$p-H7-OPEN.ndjson"; cat "$src/EMPTY-ADAPTIVE.log" >"$p-H7.log"
        fi
      done
      for j in $(seq 0 15); do
        python3 "$src/make-width-input.py" "M32-L8-S$j-H7-OPEN.ndjson"
      done >M32-L8-H8-IN.txt
      MAX=8 WIDTHS=8 IN=M32-L8-H8-IN.txt OUT=M32-L8-H8-OPEN.ndjson node adaptive-stratum.js >M32-L8-H8.log
    elif [ "$l" -ge 9 ] && [ "$l" -le 12 ]; then
      g++ -std=c++20 -O3 -DLEAF_COUNT="$l" score-repair.cpp -o score-repair
      p="M32-L$l-SCORE-REPAIR"
      ./score-repair "SK$l.txt" "M32-L$l-RESIDUE.txt" >"$p-RESIDUE.txt" 2>"$p.log"
      SKEL="SK$l.txt" SKCOUNT="$n" MAX=7 WIDTHS=3,4,5,6,7 IN="$p-RESIDUE.txt" OUT="$p-H7-OPEN.ndjson" node adaptive-stratum.js >"$p-H7.log"
      python3 "$src/make-width-input.py" "$p-H7-OPEN.ndjson" >"$p-H8-IN.txt"
      if [ -s "$p-H8-IN.txt" ]; then
        SKEL="SK$l.txt" SKCOUNT="$n" MAX=8 WIDTHS=8 IN="$p-H8-IN.txt" OUT="$p-H8-OPEN.ndjson" node adaptive-stratum.js >"$p-H8.log"
      else
        : >"$p-H8-OPEN.ndjson"; cat "$src/EMPTY-ADAPTIVE.log" >"$p-H8.log"
      fi
    elif [ "$l" -le 14 ]; then
      SKEL="SK$l.txt" SKCOUNT="$n" MAX=6 IN="M32-L$l-RESIDUE.txt" OUT="M32-L$l-H6-OPEN.ndjson" node adaptive-stratum.js >"M32-L$l-H6.log"
    fi
  fi
  sha256sum -c "$src/LEAF-$l.sha256"
  echo "ORDER17-HOST32-LEAF-$l-DEEP-EXACT-PASS"
elif [ "${1:-}" = "--deep" ]; then
  for l in $(seq 7 15); do bash "$src/replay.sh" --leaf "$l"; done

else
  sha256sum -c SOURCE.sha256
  python3 check-shapes.py | diff - SHAPES.log
  node signed-tree-census.js | diff - B17-SIGNED-ORBIT-COUNT.log
  python3 check.py
fi
