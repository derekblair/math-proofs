#!/usr/bin/env bash
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cxx=${CXX:-g++}
py=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1
for entry in "robust_unary.cpp unary" "robust_binary.cpp binary" "independent_robust_binary.cpp verify";do
 read -r src name <<<"$entry"
 "$cxx" -std=c++20 -O3 -DEG_LAST_GAIN=3 "$here/$src" -o "$tmp/$name"
done
"$cxx" -std=c++20 -O3 "$here/robust13_core_replay.cpp" -o "$tmp/core"
"$tmp/unary" 3 >"$tmp/u"
"$py" "$here/noninvariant_pool.py" 3 "$tmp/u" >"$tmp/p"
"$tmp/binary" 3 <"$tmp/p" >"$tmp/b"
test "$(wc -l <"$tmp/u")" = 1812
test "$(wc -l <"$tmp/b")" = 456841
"$tmp/verify" 3 <"$tmp/b"
gzip -cd "$here/partial13-g3-higher.jsonl.gz" >"$tmp/higher"
test "$(wc -l <"$tmp/higher")" = 251155
"$py" "$here/verify_robust13_literals.py" 3 "$tmp/higher"
"$py" - "$tmp/higher" >"$tmp/clauses" <<'PY'
from sys import argv
import json
for l in open(argv[1]):
    _,support,_=json.loads(l)
    print(len(support),*(v for q in support for v in q))
PY
"$tmp/core" "$tmp/p" "$tmp/b" "$tmp/clauses" 13 34 1000000 >"$tmp/candidate" 2>"$tmp/result"
test ! -s "$tmp/candidate"
grep -Fx 'EXHAUSTED 211295' "$tmp/result"
