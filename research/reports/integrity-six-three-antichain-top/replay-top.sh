#!/usr/bin/env bash
# Exact upper-size search, independent of the four long scan partitions.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
low="$here/../integrity-six-three-antichain-low"
out="${1:-$(mktemp -d)}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
cp "$low"/*.py "$low"/*.cpp "$low"/*.inc "$low"/inputs.sha256 "$low"/replay.sh "$out/"
cp "$here"/*.cpp "$out/"
cd "$out"
if [[ ! -s signature0 || ! -s major0 ]]; then
  bash replay.sh
fi
grep -E ' (major0|signature0)$' inputs.sha256 | sha256sum -c -
for f in signature-bound signature-floor anti-wide-vg; do
  "${CXX:-g++}" -O3 -std=c++17 "$f.cpp" -o "$f"
done
"${CXX:-g++}" -O3 -std=c++17 wide-gmp.cpp -lgmpxx -lgmp -o wide-gmp
./signature-bound 0 25000000 0 > cap.txt
grep -Eq '^0 max 33 calls 7084928 capped 0 ' cap.txt
./signature-floor 0 65000000 0 31 > wide.txt 2> top-count.txt
grep -Fx 'top complete 10078 calls 31336875 cap 0' top-count.txt
python3 - <<'PY'
from pathlib import Path
S=[line.split(':',1)[1].split() for line in Path('wide.txt').read_text().splitlines()]
Path('vg-input.txt').write_text(''.join(f'{len(row)} '+ ' '.join(row)+'\n' for row in S))
PY
./anti-wide-vg < vg-input.txt > flags.txt
python3 - <<'PY'
from pathlib import Path
from collections import Counter
rows=Path('wide.txt').read_text().splitlines()
flags=[int(x) for x in Path('flags.txt').read_text().splitlines()]
assert len(rows)==len(flags)==10078
assert set(flags)=={0,1}
counts=Counter((int(row.split(':')[0]),flag) for row,flag in zip(rows,flags))
assert counts=={(31,1):4927,(31,0):3721,(32,1):702,(32,0):660,(33,1):20,(33,0):48}
Path('residual.txt').write_text(''.join(row+'\n' for row,flag in zip(rows,flags) if flag==0))
PY
sha256sum -c "$here/rows.sha256"
./wide-gmp 0 residual.txt > gmp.txt
grep -Fx 'terminal GMP exact hits 4429 wrong majority 458 local probes 0 cross 0' gmp.txt
