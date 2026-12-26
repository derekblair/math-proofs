#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
work="$(cd "${1:?full prepared data}" && pwd)"
h="${2:?7 or 8}"
cd "$work"
if [[ "$h" == 7 ]]; then inp="OPEN36.ndjson"; max=512
elif [[ "$h" == 8 ]]; then inp="NARROW7-OPEN.ndjson"; max=48
else exit 2;fi
n=$(wc -l < "$inp")
if (( n>max )); then printf 'DEFERRED h=%s unresolved=%s limit=%s\n' "$h" "$n" "$max"; exit 4;fi
if (( $(awk '/MemAvailable/{print $2}' /proc/meminfo) < 2621440 )); then echo MEMORY-BUDGET; exit 5;fi
mkdir -p "narrow$h"
python3 - "$inp" "$h" <<'PY'
from pathlib import Path
import json,sys
G={}
for x in map(json.loads,Path(sys.argv[1]).read_text().splitlines()):
  G.setdefault(x['leaf'],[]).append((x['j'],x['m']))
for l,X in G.items():
  assert len(X)==len(set(X))
  (Path('narrow'+sys.argv[2])/f'{l}.in').write_text(''.join(f'{a} {b}\n' for a,b in sorted(X)))
PY
for i in narrow"$h"/*.in; do
  [[ -f "$i" ]] || continue
  L="${i##*/}";L="${L%.in}"; stem="narrow$h/$L"
  KERNEL="$src/../adaptive15.js" SKEL="SK$L.txt" SKCOUNT="$(wc -l <"SK$L.txt")" SEATS=36 MAX="$h" WIDTHS="$h" IN="$i" OUT="$stem.open" \
    timeout 480s python3 "$src/measure.py" "width-$h-L$L" node --max-old-space-size=2000 "$src/adaptive19-cold.js" > "$stem.log" 2>"$stem.progress"
done
python3 - "$inp" "$h" <<'PY'
import json,sys
from pathlib import Path
from collections import Counter
p,h=sys.argv[1:]
D=Path('narrow'+h)
S={(x['leaf'],x['j'],x['m']):x for x in map(json.loads,Path(p).read_text().splitlines())}
N=[];seen=set();checks=0;passed=0
for i in sorted(D.glob('*.in')):
  l=int(i.stem)
  T={(l,*map(int,z.split())) for z in i.read_text().splitlines()}
  assert T<=S.keys() and not T&seen
  seen|=T
  d=json.loads(i.with_suffix('.log').read_text())
  assert d['target']==36 and d['raw']==d['distinct']==len(T)
  s=sum(x[0] for x in d['acc'].values())
  assert d['open']+s==len(T)
  assert d['checked']==sum(x[1] for x in d['acc'].values())==s*{7:1343,8:25096}[int(h)]
  V=[json.loads(z) for z in i.with_suffix('.open').read_text().splitlines()]
  assert len(V)==d['open']
  for x in V:
     k=(l,x['i'],x['m'])
     assert k in T
     N.append(S[k])
  passed+=s;checks+=d['checked']
assert seen==S.keys()
with open(f'NARROW{h}-OPEN.ndjson','w') as f:
 for x in N:f.write(json.dumps(x,separators=(',',':'))+'\n')
print('width',h,'input',len(S),'passed',passed,'checks',checks,'open',len(N))
PY
