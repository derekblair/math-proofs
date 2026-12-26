from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run,check_output
from itertools import product
from collections import defaultdict
root=Path(__file__).resolve().parent
with TemporaryDirectory() as td:
 for f in ('one-h','two-h'):
    exe=str(Path(td)/f)
    run(['c++','-O3','-std=c++20',str(root/('rank-six-t6-m30-c10-'+f+'.cpp')),'-o',exe],check=True)
    D=defaultdict(set)
    for s in check_output([exe,'8'],text=True).splitlines():
        if s.startswith('tuple '):
            k,*v=map(int,s.split()[1:]);D[k].add(tuple(v))
    assert D[4]
    for ks in ((2,2,6),(2,4,4)):
        if f=='two-h':
            assert all(tuple(map(sum,zip(*r)))!=(92,8,10,10,4)
                       for r in product(*(D[k] for k in ks)))
        else:
            tests=[([0,1,4],{(92,8,11,4,5),(92,7,11,1,5)}),
                   ([1,1,1],{(92,8,11,2,3)}),([0,0,1],{(92,8,11,0,1)})]
            for ds,totals in tests:
                assert not any(sorted(t[4] for t in r)==ds and tuple(map(sum,zip(*r))) in totals and (ds!=[1,1,1] or all(t[3]<=1 for t in r))
                               for r in product(*(D[k] for k in ks)))
    print(f,'C=10 allocations excluded')
