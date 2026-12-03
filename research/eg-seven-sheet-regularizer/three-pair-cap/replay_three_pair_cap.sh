#!/usr/bin/env bash
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
export PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH="$here/..${PYTHONPATH:+:$PYTHONPATH}"
P=$(mktemp -d)
trap 'rm -rf "$P"' EXIT
sha256sum -c THREE-PAIR-CAP.sha256
for g in 3 5; do
  python3 verify_three.py "$g" "gain$g.min.gz" --clauses >"$P/checked$g" 2>"$P/replay$g"
  case "$g" in
    3) expected=19262; rows=116802;;
    5) expected=14207; rows=85650;;
  esac
  test "$(wc -l <"$P/checked$g")" = "$expected"
  grep -F "gain $g supports $expected literal phase rows $rows " "$P/replay$g"
  if [[ "${1:-}" == --full ]];then
    "${CXX:-g++}" -std=c++20 -O3 -DLAST_GAIN="$g" triple_cap.cpp -o "$P/miner"
    gzip -cd census-triplets.txt.gz | "$P/miner" >"$P/full$g"
    python3 shrink.py "$P/full$g" | gzip -n -9 >"$P/compact$g"
    cmp "gain$g.min.gz" "$P/compact$g"
  fi
done
