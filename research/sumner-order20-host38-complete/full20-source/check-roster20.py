from pathlib import Path
import sys
from collections import defaultdict
C={int(a):(int(b),int(c)) for a,b,c,*_ in (x.split() for x in Path(sys.argv[1]).read_text().splitlines())}
R=defaultdict(list)
for ze in Path('SHARDS.tsv').read_text().splitlines():
    l,a,b,g,p=ze.split();l,a,b,g=map(int,(l,a,b,g))
    assert 9<=l<=17 and a<b and b-a<=1024 and g>0
    R[l].append((a,b,g,p))
for l in range(9,18):
    root=Path(f'SK{l}.txt').read_text().splitlines(keepends=True)
    now=count=0
    for a,b,g,p in sorted(R[l]):
        assert a==now and Path(p).read_text().splitlines(keepends=True)==root[a:b]
        now=b; count+=g
    assert (now,count)==C[l]==(len(root),count)
    print(l,len(R[l]),now,count)
print('N20 DISJOINT COMPLETE SHAPE RANGES VERIFIED')
