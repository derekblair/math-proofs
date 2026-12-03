#!/usr/bin/env bash
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cxx=${CXX:-g++}
py=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH="$here${PYTHONPATH:+:$PYTHONPATH}"
for entry in "robust_unary.cpp unary" "robust_binary.cpp binary" "independent_robust_binary.cpp softv" \
             "radius7_strict_binary.cpp strictb" "independent_strict_binary.cpp strictv" \
             "radius7_phase_binary.cpp phase" "verify_radius7_phase.cpp phasev"; do
  read -r src name <<<"$entry"
  "$cxx" -std=c++20 -O3 -DEG_LAST_GAIN=5 "$here/$src" -o "$tmp/$name"
done
"$tmp/unary" 3 >"$tmp/u3.jsonl"
"$tmp/unary" 6 >"$tmp/u6.jsonl"
"$py" - "$tmp" <<'PY'
from pathlib import Path
from sys import argv
from replay_radius_six import test_bundle,load
T=Path(argv[1])
w=[1,1,2,2,1,29];g=[1,1,5]
for r,n in [(3,1812),(6,1139)]:
 rows=load(T/f"u{r}.jsonl")
 assert len(rows)==n
 O=sorted({test_bundle([row],w,g,r)[0]for row in rows})
 assert len(O)==n
 (T/f"u{r}").write_text("".join(" ".join(map(str,o))+"\n"for o in O))
 print("independently verified unary",r,n,flush=True)
PY
"$py" "$here/noninvariant_pool.py" 5 "$tmp/u3.jsonl" >"$tmp/p3"
"$py" "$here/noninvariant_pool.py" 5 "$tmp/u6.jsonl" >"$tmp/p6"
"$tmp/binary" 3 <"$tmp/p3" >"$tmp/b3"
"$tmp/strictb" <"$tmp/p6" >"$tmp/b6"
"$tmp/phase" <"$tmp/p6" >"$tmp/ph"
for pair in "b3 459723" "b6 828906" "ph 468360"; do
 read -r label n <<<"$pair"
 test "$(wc -l <"$tmp/$label" | tr -d '[:space:]')" = "$n"
done
"$tmp/softv" 3 <"$tmp/b3"
"$tmp/strictv" <"$tmp/b6"
"$tmp/phasev" <"$tmp/ph"
"$py" "$here/replay_radius_seven.py" "$tmp/p6" "$tmp/b6" "$tmp/u3" "$tmp/b3" \
 "$here/radius7-g5-A.jsonl.gz" "$here/radius7-g5-S.jsonl.gz" "$tmp/ph" "$here/radius7-g5-N.jsonl.gz"
