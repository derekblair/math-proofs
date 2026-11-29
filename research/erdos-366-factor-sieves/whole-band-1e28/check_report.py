from pathlib import Path
from ast import literal_eval
import re, sys
p=Path(sys.argv[1] if len(sys.argv)>1 else '.')
report=(p/'main.log').read_text().splitlines()
fields=['cube_full','ignored_cubes','candidates_after_wheel','perfect_square_or_cube','batch_tested','other_hits','forward_root_hits','reverse_root_hits']
tot={k:0 for k in fields}
fmt=re.compile(r'(\d+) L=(\d+) X=(\d+) P=(\d+) (.*)')
last=10**27
assert len(report)==10
for i,l in enumerate(report[:8]):
    m=fmt.fullmatch(l)
    assert m and int(m[1])==i and int(m[2])==last+1
    last=int(m[3])
    r={k:int(v) for k,v in (w.split('=') for w in m[5].split())}
    assert list(r)==fields
    for k,v in r.items():tot[k]+=v
    assert r['other_hits']==r['perfect_square_or_cube']==r['forward_root_hits']==r['reverse_root_hits']==0
assert last==10**28
assert report[8].startswith(f'TOTAL {10**27+1} {10**28} ')
assert literal_eval('{'+report[8].split('{',1)[1])==tot
assert report[9].startswith('seconds ')
assert tot==dict(zip(fields,[4198929031,1154434690,1890046829,0,1890046829,0,0,0]))
s=(p/'independent-count.log').read_text().strip()
assert s==f'({10**27+1},{10**28+1}] primes=105421104 count=5353363721'
assert int(s.split('=')[-1])==tot['cube_full']+tot['ignored_cubes']
assert tot['ignored_cubes']==2154434690-10**9
q=(p/'pure39.log').read_text().strip()
assert q=='ROOTS 2 10000000000000 total=9050013 sum=30200656241816526905 wheel=6321261 root_hits=0 batch_hits=0'
print('Eight contiguous exact shards, 5,353,363,721 successors, independent counts agree, zero forward pairs.')
