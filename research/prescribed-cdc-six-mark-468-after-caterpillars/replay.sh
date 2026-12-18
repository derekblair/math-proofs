#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 - <<'PY'
from pathlib import Path
import re
lines=Path('STATE-482.log').read_text().splitlines()
assert lines[0] == 'graph 279375 1397635'
pairs=[tuple(map(int,l.split())) for l in lines[1:]]
assert tuple(p for p,v in pairs)==tuple(range(71))
assert all(25*v<=225+82*p for p,v in pairs)
assert all(4*v<=36+13*p for p,v in pairs if p<=50)
match=re.search(r'def shaft : List Nat := \[(.*?)\]',Path('Bound.lean').read_text())
assert [int(v) for v in match[1].split(',')] == [v for p,v in pairs]
rows=[(3,60),(4,55),(5,50),(6,40),(7,31),(8,25),(9,20),(10,19)]
ans=[]
for m,b in rows:
    s=2*m-3
    words=(36*s+13*b)//4 if b<=50 else (225*s+82*b)//25
    ans.append(2*(2*m-2+words)+2)
assert max(ans)==468
print(*ans)
PY
"${LEAN:-lean}" Bound.lean
