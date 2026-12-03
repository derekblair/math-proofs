"""Replay the five-variable pair-mask screen for all-C low allocations."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run,check_output
from itertools import product
from collections import defaultdict
with TemporaryDirectory() as td:
    exe=str(Path(td)/'screen')
    run(['c++','-O3','-std=c++20',str(Path(__file__).with_name('rank-six-t6-m30-pair-masks.cpp')),'-o',exe],check=True)
    out=check_output([exe,'8'],text=True)
D=defaultdict(set)
for s in out.splitlines():
    if s.startswith('tuple '):
        k,*v=map(int,s.split()[1:]);D[k].add(tuple(v))
assert not D[2] and D[4]=={(32,4,4)} and D[6]=={(34,2,6)}
assert len(D[8])==7
for ks in ((2,4,8),(2,6,6),(4,4,6)):
    assert all(tuple(map(sum,zip(*r)))!=(92,8,12) for r in product(*(D[k] for k in ks)))
print('All fourteen-C-low allocations excluded')
