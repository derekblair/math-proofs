#!/usr/bin/env bash
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
base="$here/.."
cap="$base/three-pair-cap"
P=$(mktemp -d)
trap 'rm -rf "$P"' EXIT
export PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH="$base${PYTHONPATH:+:$PYTHONPATH}"
cd "$here"
sha256sum -c RADIUS-ELEVEN-G3.sha256
(cd "$base" && sha256sum -c RADIUS-NINE-G3.sha256 && sha256sum -c RADIUS-TEN-G3.sha256)
(cd "$cap" && sha256sum -c THREE-PAIR-CAP.sha256 && sha256sum -c GAIN3-EXTENSION.sha256)
for spec in "robust_unary unary" "robust_binary softb" "radius7_strict_binary strictb" \
  "independent_robust_binary softv" "independent_strict_binary strictv" \
  "radius7_phase_binary phase" "verify_radius7_phase phasev"; do
    read -r src exe <<<"$spec"
    "${CXX:-g++}" -O3 -std=c++20 -DEG_LAST_GAIN=3 "$base/$src.cpp" -o "$P/$exe"
done
for n in 3 6; do
    "$P/unary" "$n" >"$P/u$n.jsonl"
    python3 "$base/noninvariant_pool.py" 3 "$P/u$n.jsonl" >"$P/p$n"
done
python3 - "$P" <<'PY'
from pathlib import Path
from sys import argv
from replay_radius_six import load,test_bundle
p=Path(argv[1])
for n,m in ((3,1812),(6,1139)):
    rows=load(p/f"u{n}.jsonl")
    T={test_bundle([r],[1,1,2,2,1,29],[1,1,3],n)[0] for r in rows}
    assert len(rows)==len(T)==m
    (p/f"u{n}").write_text("".join(" ".join(map(str,t))+"\n" for t in sorted(T)))
    print("verified unary",n,m)
PY
"$P/softb" 3 <"$P/p3" >"$P/b3"
"$P/strictb" <"$P/p6" >"$P/b6"
"$P/phase" <"$P/p6" >"$P/phase.txt"
test "$(wc -l <"$P/b3")" = 456841
test "$(wc -l <"$P/b6")" = 827767
test "$(wc -l <"$P/phase.txt")" = 464278
"$P/softv" 3 <"$P/b3"
"$P/strictv" <"$P/b6"
"$P/phasev" <"$P/phase.txt"
python3 "$cap/verify_three.py" 3 "$cap/gain3.min.gz" --clauses >"$P/cap"
python3 "$cap/verify_three.py" 3 "$cap/gain3-specific.min.gz" --clauses >>"$P/cap"
test "$(wc -l <"$P/cap")" = 35723
python3 verify_gain3_dynamic.py <(gzip -dc "$base/radius9-g3-A.jsonl.gz") \
  <(gzip -dc "$base/radius10-g3-A.jsonl.gz") <(gzip -dc radius11-g3-A.jsonl.gz) >"$P/strict"
test "$(wc -l <"$P/strict")" = 390157
"${CXX:-g++}" -O3 -std=c++20 "$base/radius-eleven-g5/r11-static.cc" -o "$P/finite"
: >"$P/empty"
"$P/finite" "$P/p6" "$P/b6" "$P/u3" "$P/b3" "$P/empty" "$P/strict" "$P/phase.txt" "$P/cap" 4000000 >"$P/out" 2>"$P/status"
cat "$P/status"
test ! -s "$P/out"
grep -E '^EXHAUSTED [0-9]+$' "$P/status"
