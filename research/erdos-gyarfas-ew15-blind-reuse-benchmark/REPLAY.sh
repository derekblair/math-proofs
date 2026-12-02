#!/bin/sh
set -eu
p=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT HUP INT TERM
base64 -d "$p/benchmark.tar.gz.b64" >"$stage/benchmark.tar.gz"
printf '%s  %s\n' f880dea1d861c95a12250ce64fa9cfa32b2da2b0137472e06da4e51cdf626d15 "$stage/benchmark.tar.gz" | sha256sum -c -
tar -xzf "$stage/benchmark.tar.gz" -C "$stage" --strip-components=1
cd "$stage"
sha256sum -c SHA256SUMS
for f in PROOF.md reuse.py zs.py ceg.py remaining.py; do cmp "$p/$f" "$f"; done
python3 -B remaining.py 88 9 512 SEEDS.log CEG.log >ROOT-REMAINING.log
diff -u REMAINING.log ROOT-REMAINING.log
python3 -B - <<'PY'
import ast
from pathlib import Path
from reuse import canon, query
count=0
for path in ('SEEDS.log','CEG.log'):
    lines=Path(path).read_text().splitlines()
    for i in [0,*range(17,len(lines),23),len(lines)-1]:
        key=ast.literal_eval(lines[i])
        assert canon(key)==key and query(key)[0] is False, (path,i)
        count+=1
assert count==61
print('STATIC-512 AND FRESH-61-NOGOOD-CONTROLS PASS')
PY
