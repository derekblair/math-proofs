#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
data="$(cd "${1:?verified streamed data}" && pwd)"
check="${2:?exact verified prefix report}"
out="${3:?new terminal evidence directory}"
mkdir -p "$out";out="$(cd "$out" && pwd)"
grep -Fxq 'EXACT HOST38 WIDTH6 PREFIX, LEAVES9-17' "$check"
cd "$src"
tail="$data/OPEN38-L9-17.ndjson"
python3 audit-open20.py "$data" "$tail" > "$out/LITERAL-AUDIT.log"
timeout 300s python3 high-multicore20.py "$data" "$tail" > "$out/MULTICORE.log"
python3 verify-high-multicore20.py "$data" "$tail" "$out/MULTICORE.log" > "$out/INDEPENDENT.log"
python3 - "$tail" "$out" <<'PY'
from pathlib import Path
import ast,json,sys
R={(x['leaf'],x['global_shape'],x['m']):x for x in map(json.loads,Path(sys.argv[1]).read_text().splitlines())}
D=Path(sys.argv[2]); N=[];seen=set()
for x in (D/'MULTICORE.log').read_text().splitlines():
 if x.startswith('TOTAL'):continue
 l,a,m,q=x.split(maxsplit=3);P=tuple(map(int,(l,a,m)))
 assert P in R and P not in seen
 seen.add(P)
 if ast.literal_eval(q) is None:N.append(R[P])
assert seen==R.keys()
p=D/'AFTER-MULTICORE.ndjson';p.write_text(''.join(json.dumps(z,separators=(',',':'))+'\n' for z in N))
print('audited input',len(R),'analytic closed',len(R)-len(N),'actual unclosed',len(N))
PY
(cd "$out"; sha256sum LITERAL-AUDIT.log MULTICORE.log INDEPENDENT.log AFTER-MULTICORE.ndjson > TERMINAL-OUTPUTS.sha256)
