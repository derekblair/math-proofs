"""Two exact pair-mask screens for the weight-128 m=30 root."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run,check_output
from itertools import product
from collections import defaultdict
root=Path(__file__).resolve().parent
with TemporaryDirectory() as td:
    for f in ('one-h','clean-h'):
        exe=str(Path(td)/f)
        run(['c++','-O3','-std=c++20',str(root/('rank-six-t6-m30-'+f+'.cpp')),'-o',exe],check=True)
        out=check_output([exe,'8'],text=True)
        D=defaultdict(set)
        for s in out.splitlines():
            if s.startswith('tuple '):
                k,*v=map(int,s.split()[1:]);D[k].add(tuple(v))
        if f=='one-h':
            for ks in ((2,2,8),(2,4,6),(4,4,4)):
                assert all(sorted(t[3] for t in r)!=[0,1,4] or
                           tuple(map(sum,zip(*r)))!=(92,8,11,5)
                           for r in product(*(D[k] for k in ks)))
        else:
            assert not D[2] and D[4]=={(32,4,4,0),(32,5,4,3)}
        print(f, 'exact checks passed')
