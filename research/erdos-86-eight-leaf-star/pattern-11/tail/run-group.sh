#!/usr/bin/env bash
set -euo pipefail
i="$1";p="$2"
python3 - "$i" "$p" <<'PY' >"cases-$i-$p.txt"
import sys
from enumerate_cases import gen
i,p=map(int,sys.argv[1:])
z=gen(i,p)
if p==8:
 for (t,a),n in sorted(z.items()):print(t,i,a)
else:
 for (s,d),n in sorted(z.items(),key=lambda t:t[1]):print(i,s,d,n)
PY
if [[ "$p" = 8 ]];then
 grep -vFx 'size 1 4' "cases-$i-$p.txt" | xargs -r -L1 -P2 bash cold-case.sh p8
else
 grep -vFx '1 2,4,0,1,3,3,3,4 1,4 144' "cases-$i-$p.txt" | xargs -r -L1 -P2 bash cold-case.sh p6
fi
