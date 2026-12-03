#!/usr/bin/env bash
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cxx=${CXX:-g++}
py=${PYTHON:-python3}
export PYTHONDONTWRITEBYTECODE=1
: >"$tmp/seed"
gzip -cd "$here/core12-g3-leaf-ledger.jsonl.gz" >"$tmp/leaves"
"$py" "$here/verify_k12_leaves.py" "$tmp/leaves"
"$py" - "$tmp/leaves" >"$tmp/ledger" <<'PY'
import json,sys
for l in open(sys.argv[1]):
    support,_,_=json.loads(l)
    print(*(x for row in support for x in row))
PY
test "$(wc -l <"$tmp/ledger")" = 384
for entry in "unary.cc unary" "binary.cc binary" "binary_verify.cc verify";do
 read -r source name <<<"$entry"
 "$cxx" -std=c++17 -O3 -DEG_LAST_GAIN=3 "$here/$source" -o "$tmp/$name"
done
"$cxx" -std=c++20 -O3 "$here/g3_k12_independent.cpp" -o "$tmp/replay"
"$tmp/unary" 32 >"$tmp/u"
"$py" "$here/noninvariant_pool.py" 3 "$tmp/u" >"$tmp/p"
"$tmp/binary" 32 <"$tmp/p" >"$tmp/b"
test "$(wc -l <"$tmp/u")" = 1840
test "$(wc -l <"$tmp/b")" = 445954
"$tmp/verify" <"$tmp/b"
"$tmp/replay" "$tmp/p" "$tmp/b" "$tmp/seed" 12 34 2400000 "$tmp/ledger" 2>"$tmp/result"
grep -Fx "partial-core leaves 384 verified ledger hits 384 of 384" "$tmp/result"
grep -Fx "EXHAUSTED 2202452" "$tmp/result"
