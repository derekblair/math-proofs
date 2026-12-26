#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
work="$(cd "${1:?prepared data}" && pwd)"
L="${2:?leaf stratum}"; a="${3:?range start}"; driver="${4:-adaptive19.js}"
cd "$work"
stem="runs/L$L-$a"
d="runs/refine-L$L-$a"
[[ -f "$stem.done" && -f "$stem.deferred" ]] || exit 2
grep -Eq '^ADAPTIVE-BUDGET raw=[0-9]+$' "$stem.deferred"
sha256sum --quiet -c "$stem.sha256"
read -r l aa b g sk < <(awk -v L="$L" -v a="$a" '$1==L&&$2==a' SHARDS.tsv)
[[ "$l" = "$L" && "$aa" = "$a" ]]
if (( $(df -Pk . | awk 'NR==2{print $4}') < 3145728 )); then echo DISK-BUDGET; exit 5;fi
if (( $(awk '/MemAvailable/{print $2}' /proc/meminfo) < 1572864 )); then echo MEMORY-BUDGET; exit 6;fi
mkdir -p "$d"
python3 - "$stem.hall" "$d" <<'PY'
from pathlib import Path
import collections,sys
p,d=map(Path,sys.argv[1:])
R=[(int(l.split()[0]),l) for l in p.read_text().splitlines(keepends=True)]
q=2
while True:
    K=collections.defaultdict(list)
    for i,r in R:K[i%q].append(r)
    if max(map(len,K.values()))<=25000:break
    q*=2
    assert q<=32
for j,S in sorted(K.items()):(d/f'{j}.in').write_text(''.join(S))
(d/'partition').write_text(f'rows={len(R)} modulus={q} max={max(map(len,K.values()))}\n')
PY
for i in "$d"/*.in; do
 j="${i%.in}"
 KERNEL="$src/../adaptive15.js" SKEL="$sk" SKCOUNT="$((b-a))" SEATS=36 MAX=6 WIDTHS=3,4,5,6 IN="$i" OUT="$j.open" \
    timeout 480s python3 "$src/measure.py" narrow-child node --max-old-space-size=1000 "$src/$driver" > "$j.log" 2>"$j.progress"
done
python3 - "$stem.hall" "$d" <<'PY'
from collections import Counter
from pathlib import Path
import json,sys
p,d=map(Path,sys.argv[1:])
X=Counter(p.read_text().splitlines()); Y=Counter()
C=Counter();M={};open=[]
for q in sorted(d.glob('*.in')):
  r=json.loads(q.with_suffix('.log').read_text())
  w=Counter(q.read_text().splitlines());Y+=w
  assert r['target']==36 and sum(w.values())==r['raw'] and r['raw']<=25000
  V=[json.loads(z) for z in q.with_suffix('.open').read_text().splitlines()]
  assert len(V)==r['open']
  assert all(f"{z['i']} {z['m']}" in w for z in V)
  assert r['distinct']==r['open']+sum(x[0] for x in r['acc'].values())
  open+=V
  for k in ('raw','distinct','checked','open'):C[k]+=r[k]
  for k,(a,b) in r['acc'].items():
      z=M.setdefault(k,[0,0]);z[0]+=a;z[1]+=b
assert X==Y and max(X.values())==1
assert len({z['key'] for z in open})==len(open)
open.sort(key=lambda z:(z['i'],z['m']))
(d/'merged.open').write_text(''.join(json.dumps(z,separators=(',',':'))+'\n' for z in open))
(d/'merged.log').write_text(json.dumps(dict(target=36,**C,acc=M),separators=(',',':'))+'\n')
PY
mv "$stem.done" "$stem.deferred-done-history"
mv "$stem.deferred" "$stem.deferred-history"
cp "$stem.sha256" "$stem.deferred-sha-history"
cp "$d/merged.log" "$stem.ada.log"
cp "$d/merged.open" "$stem.open"
files=("$sk" "$stem.raw" "$stem.coarse.log" "$stem.score" "$stem.score.log" "$stem.hall" "$stem.hall.log" "$stem.meta" "$stem.deferred-history" "$stem.deferred-sha-history" "$stem.ada.log" "$stem.open" "$d"/*.in "$d"/*.log "$d"/*.open "$d/partition")
sha256sum "${files[@]}" > "$stem.sha256"
printf 'L%s %s %s completed by quotient shards\n' "$L" "$a" "$b" > "$stem.done"
cat "$d/partition"
cat "$stem.ada.log"
