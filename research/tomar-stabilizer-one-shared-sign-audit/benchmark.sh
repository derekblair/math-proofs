#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset TOMAR_SHARED_SIGN
export TOMAR_FAST_GRIDS=1 TOMAR_FAST_LITERAL=1
node control.js > CONTROL.log
for a in 9216 4096; do
 b=$((a+1024))
 export TOMAR_MANIFEST="$a.manifest"
 node manifest.js --range "$a" "$b" > "$TOMAR_MANIFEST"
 # Pair sequentially, same environment and one CPU-heavy test at a time.
 { time node run.js 0 1 > "$a.original.log" 2> "$a.original.cpu"; } 2> "$a.original.wall"
 { time TOMAR_SHARED_SIGN=1 node run.js 0 1 > "$a.closure.log" 2> "$a.closure.cpu"; } 2> "$a.closure.wall"
 cmp "$a.original.log" "$a.closure.log"
 python3 - "$a" "$b" <<'PY'
import hashlib,json,sys
from pathlib import Path
a,b=sys.argv[1:]
r=json.loads(Path(f's1-{a}-{b}.done.json').read_text())
def h(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert h(f'{a}.manifest')==r['manifestSHA256']
assert h(f'{a}.original.log')==r['stdoutSHA256']==h(f'{a}.closure.log')
print(a,b,r['stdoutSHA256'])
for mode in ['original','closure']:
 q=json.loads(Path(f'{a}.{mode}.cpu').read_text())
 print(mode,q['usage']['userCPUTime'],q['usage']['systemCPUTime'],q['usage']['maxRSS'],Path(f'{a}.{mode}.wall').read_text().strip().replace('\n',' '))
PY
done
