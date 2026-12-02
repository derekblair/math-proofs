#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 gen3.py
python3 lpgen.py
python3 pair3.py 0
for s in fibre weak-signatures weak-smooth-reduced signature-forward-low; do
  "${CXX:-g++}" -O3 -std=c++17 "$s.cpp" -o "$s"
done
./fibre 0
./weak-signatures 0 130000
python3 - <<'PY'
from pathlib import Path
L=Path('major0').read_text().splitlines();n,m=map(int,L[0].split())
S=Path('signature0').read_text().splitlines()
assert tuple(map(int,S[0].split()))==(n,m)
assert len(S[n+1:])==m
Q=[q for q in S[n+1:] if q.split()[2]!='0']
assert len(Q)==92121
Path('major0-smooth').write_text(f'{n} {len(Q)}\n'+'\n'.join(L[1:n+1])+'\n'+'\n'.join(' '.join(q.split()[:2]) for q in Q)+'\n')
PY
./weak-smooth-reduced 0 130000 0 0 20
sha256sum -c inputs.sha256
./signature-forward-low 250000000 20 0 15 0 0 558 >terminal.log 2>progress.log
grep -E '^calls 138085416 capped 0 .* exact 37407603 hits 37407603 wrong 7277181 vg 6118646 ' terminal.log
