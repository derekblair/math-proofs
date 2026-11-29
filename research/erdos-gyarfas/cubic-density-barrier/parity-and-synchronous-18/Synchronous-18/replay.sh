#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"; src=$PWD
sha256sum -c MANIFEST.sha256
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cxx=${CXX:-c++}
"$cxx" -std=c++20 -O3 audit18.cpp -o "$tmp/audit18"
cp seed18.g6 "$tmp/"
cd "$tmp"
if [ -n "${GENG:-}" ]; then
 "$GENG" -q -f -d4 -D4 18 > catalog.g6
 diff -u <(LC_ALL=C sort catalog.g6) <(LC_ALL=C sort seed18.g6)
fi
./audit18 > got.log
cmp got.log "$src/AUDIT18.log"
if [ "${FULL_PYTHON:-0}" = 1 ]; then
 cp "$src/commonN.py" "$src/fastappend.py" .
 PYTHONDONTWRITEBYTECODE=1 python3 fastappend.py 18 > python-all.log
 head -34 python-all.log | cmp "$src/FAST18.log" -
 python3 - "$src/FAST18-TAIL.log" <<'PY'
import sys
from pathlib import Path
a=Path('python-all.log').read_text().splitlines()[34:]
b=Path(sys.argv[1]).read_text().splitlines()
assert len(a)==len(b)==30
assert all(x.split()[:2]==y.split()[:2] and int(x.split()[-1])-90==int(y.split()[-1]) for x,y in zip(a,b))
PY
fi
cd "$src"
python3 verify.py
