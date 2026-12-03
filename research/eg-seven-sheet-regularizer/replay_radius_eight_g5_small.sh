#!/usr/bin/env bash
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cxx=${CXX:-g++}
py=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH="$here${PYTHONPATH:+:$PYTHONPATH}"
for entry in "robust_unary.cpp unary" "robust_binary.cpp softb" "independent_robust_binary.cpp softv" \
  "radius7_strict_binary.cpp strictb" "independent_strict_binary.cpp strictv"; do
 read -r src name <<<"$entry"
 "$cxx" -std=c++20 -O3 -DEG_LAST_GAIN=5 "$here/$src" -o "$tmp/$name"
done
for r in 3 6; do
 "$tmp/unary" "$r" >"$tmp/u$r.jsonl"
 "$py" "$here/noninvariant_pool.py" 5 "$tmp/u$r.jsonl" >"$tmp/p$r"
done
"$py" - "$tmp" <<'PY'
from pathlib import Path
from sys import argv
from replay_radius_six import load,test_bundle
p=Path(argv[1])
w,g=[1,1,2,2,1,29],[1,1,5]
for r,expected in ((3,1812),(6,1139)):
    rows=load(p/f"u{r}.jsonl")
    assert len(rows)==expected
    terms=set()
    for row in rows:
        z=test_bundle([row],w,g,r)
        assert len(z)==1
        terms.add(z[0])
    assert len(terms)==expected
    (p/f"u{r}").write_text("".join(" ".join(map(str,o))+"\n"for o in sorted(terms)))
    print("independently verified unary",r,expected,flush=True)
PY
"$tmp/softb" 3 <"$tmp/p3" >"$tmp/b3"
"$tmp/strictb" <"$tmp/p6" >"$tmp/b6"
test "$(wc -l <"$tmp/b3")" = 459723
test "$(wc -l <"$tmp/b6")" = 828906
"$tmp/softv" 3 <"$tmp/b3"
"$tmp/strictv" <"$tmp/b6"
: >"$tmp/empty"
"$py" "$here/replay_center_radii.py" 8 4 5 "$tmp/p6" "$tmp/b6" "$tmp/u3" "$tmp/b3" \
 "$tmp/empty" "$here/radius8-g5-A-small.jsonl.gz"
