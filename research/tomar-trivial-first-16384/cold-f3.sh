#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test "$#" = 4
lo="$1"; hi="$2"; baseline="$3"; out="$4"
mkdir -p "$out"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export TOMAR_FAST_GRIDS=1 TOMAR_FAST_LITERAL=1 TOMAR_MANIFEST="$tmp/manifest.log"
node manifest.js --range "$lo" "$hi" > "$TOMAR_MANIFEST"
node run-f3.js > "$tmp/status.log" 2> "$tmp/time.log"
python3 - "$lo" "$hi" "$baseline" "$out" "$tmp" <<'PY'
import sys, hashlib, json, os, tempfile
from pathlib import Path
lo,hi=map(int,sys.argv[1:3]); baseline,out,tmp=map(Path,sys.argv[3:])
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
manifest=tmp/'manifest.log'; statuses=tmp/'status.log'
b=baseline/f's1-{lo}-{hi}.done.json'
if not b.is_file():
    sys.exit(f'No completed prior receipt for {lo}:{hi}, independent run not credited')
old=json.loads(b.read_text())
assert old['key']['lo']==lo and old['key']['hi']==hi and old['summary']['charts']==hi-lo
assert old['manifestSHA256']==sha(manifest) and old['stdoutSHA256']==sha(statuses)
assert len(statuses.read_text().splitlines())==hi-lo
names=['split-affine.js','affine-f3.js','run-f3.js','cold-f3.sh']
row=dict(lo=lo,hi=hi,baselineReceiptSHA256=sha(b),exactMatch=True,source={n:sha(Path(n)) for n in names},
         manifestSHA256=old['manifestSHA256'],stdoutSHA256=old['stdoutSHA256'],summary=old['summary'],time=json.loads((tmp/'time.log').read_text()))
with tempfile.NamedTemporaryFile(mode='w',dir=out,delete=False) as f:
    name=f.name
    print(json.dumps(row,sort_keys=True),file=f)
    f.flush();os.fsync(f.fileno())
try:
    os.link(name,out/f's1-{lo}-{hi}.f3.json')
finally:
    os.unlink(name)
print(json.dumps(row,sort_keys=True))
PY
