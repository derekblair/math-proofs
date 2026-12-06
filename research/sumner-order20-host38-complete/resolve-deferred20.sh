#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/full20-source"
data="$(cd "${1:?freshly finished primary data}" && pwd)"
L="${2:?leaf stratum}"; a="${3:?original start}"; mode="${4:-batch}"
cd "$data"; D="runs/L$L-$a"; G="$D/RESOLVED-WIDTH6"
exec 9>"$D/owner.lock";flock -n -x 9 || exit 3
if (( $(df -Pk . | awk 'NR==2{print $4}')<3145728 ));then echo DISK-BUDGET;exit 4;fi
if (( $(awk '/MemAvailable/{print $2}' /proc/meminfo)<2097152 ));then echo RAM-BUDGET;exit 4;fi
read -r l aa b g sk < <(awk -v L="$L" -v a="$a" '$1==L && $2==a' SHARDS.tsv)
[[ "$l" == "$L" && "$aa" == "$a" ]]
rev="$(sha256sum "$src/SOURCE.sha256"|cut -d' ' -f1)"
python3 "$src/commit20.py" resume "$D" "$L" "$a" "$b" "$g" "$sk" "$rev" "$mode"
grep -Fxq 'width6 raw cap 25000: preserve exact range and split later' "$D/deferred.txt"
test "$(wc -l <"$D/narrow.txt")" -gt 25000
mkdir -p "$G"
python3 - "$D" "$G" "$((b-a))" <<'PY'
from collections import Counter
from pathlib import Path
import sys,json
D,G=map(Path,sys.argv[1:3]); span=int(sys.argv[3])
M=json.loads((D/'manifest.json').read_text())
assert M['status']=='DEFERRED'
raw=(D/'narrow.txt').read_text().splitlines(keepends=True)
assert len(raw)==len(set(raw))==M['enhanced'][3]
weights=Counter(int(r.split()[0]) for r in raw)
assert all(0<=k<span for k in weights)
acc=0; candidates=[]
for k in range(span-1):
 acc+=weights[k]
 if 0<acc<=25000 and 0<len(raw)-acc<=25000:
   candidates.append((abs(2*acc-len(raw)),k+1,acc))
assert candidates,'no disjoint bounded interval division'
_,cut,a=min(candidates)
ranges=[(0,cut),(cut,span)]
for j,(x,y) in enumerate(ranges):
 out=[r for r in raw if x<=int(r.split()[0])<y]
 assert len(out)==(a if j==0 else len(raw)-a)
 (G/f'{j}.in').write_text(''.join(out))
print('partition',len(raw),'ranges',ranges,'group sizes',[a,len(raw)-a])
(G/'partition.json').write_text(json.dumps(dict(ranges=ranges,count=len(raw),groups={0:a,1:len(raw)-a}),sort_keys=True)+'\n')
PY
dr=adaptive20.js; [[ "$mode" == cold ]] && dr=adaptive20-cold.js
for x in "$G"/*.in;do
 y="${x%.in}"
 KERNEL="$src/adaptive15.js" SKEL="$sk" SKCOUNT="$((b-a))" SEATS=38 MAX=6 WIDTHS=3,4,5,6 IN="$x" OUT="$y.open" \
 timeout 600s python3 "$src/measure.py" disjoint-width6 node --max-old-space-size=1000 "$src/$dr" > "$y.log" 2>"$y.time"
done
cp "$D/manifest.json" "$G/original-deferred-manifest.json"
cp "$D/deferred.txt" "$G/original-deferred-reason.txt"
python3 - "$D" "$G" <<'PY'
from collections import Counter
from pathlib import Path
import json,sys
D,G=map(Path,sys.argv[1:]);T=Counter();A={};S=Counter();opens=[]
part=json.loads((G/'partition.json').read_text())
for f in G.glob('*.in'):
 q=int(f.stem);U=f.read_text().splitlines()
 lower,upper=part['ranges'][q]
 assert all(lower<=int(x.split()[0])<upper for x in U)
 S.update(U)
 j=json.loads(f.with_suffix('.log').read_text())
 assert j['target']==38 and j['raw']==len(U)==part['groups'][str(q)] and len(U)<=25000
 V=list(map(json.loads,f.with_suffix('.open').read_text().splitlines()))
 assert len(V)==j['open'] and all(f"{x['i']} {x['m']}" in U for x in V)
 opens+=V
 for k in ('raw','distinct','checked','open'):T[k]+=j[k]
 for k,(a,b) in j['acc'].items():
   C=A.setdefault(k,[0,0]);C[0]+=a;C[1]+=b
assert S==Counter((D/'narrow.txt').read_text().splitlines())
assert len({x['key'] for x in opens})==len(opens)
opens.sort(key=lambda x:(x['i'],x['m']))
(D/'adaptive.log').write_text(json.dumps(dict(target=38,**T,acc=A),sort_keys=True,separators=(',',':'))+'\n')
(D/'open.ndjson').write_text(''.join(json.dumps(x,separators=(',',':'))+'\n' for x in opens))
(D/'adaptive.time').write_text(''.join(q.read_text() for q in sorted(G.glob('*.time'))))
PY
tmp="$D/.RESOLVE-COMMIT"; mkdir -p "$tmp"
for f in "$L-coarse.log" "$L-score.log" "$L-hall.log" "$L.hall" stream.json stream.time enhanced.log narrow.txt adaptive.log open.ndjson adaptive.time;do cp "$D/$f" "$tmp/$f";done
python3 "$src/commit20.py" commit "$tmp" "$L" "$a" "$b" "$g" "$sk" "$rev" "$mode"
python3 - "$D" "$G" "$tmp" <<'PY'
from pathlib import Path
import sys,hashlib,json,os
D,G,T=map(Path,sys.argv[1:])
x=json.loads((T/'manifest.json').read_text())
for q in sorted(G.iterdir()):
    if not q.is_file():continue
    rel=str(q.relative_to(D));x['artifacts_sha256'][rel]=hashlib.sha256(q.read_bytes()).hexdigest()
    x['allocated_output_bytes']+=q.stat().st_blocks*512
x['refinement']={'interval_partition':str((G/'partition.json').relative_to(D)), 'original_defer':str((G/'original-deferred-manifest.json').relative_to(D))}
dest=D/'manifest.refined.tmp'
with dest.open('w')as f:
    f.write(json.dumps(x,sort_keys=True,separators=(',',':'))+'\n')
    f.flush();os.fsync(f.fileno())
os.replace(dest,D/'manifest.json')
PY
python3 "$src/commit20.py" resume "$D" "$L" "$a" "$b" "$g" "$sk" "$rev" "$mode"
cat "$D/adaptive.log"
