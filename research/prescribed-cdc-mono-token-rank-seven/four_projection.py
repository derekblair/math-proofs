#!/usr/bin/env python3
from hashlib import sha256
from pathlib import Path
import sys
data=Path(sys.argv[1]).read_bytes()
assert sha256(data).hexdigest()=="92d930731032481c203d5cfbc219245c15c658c5aa51ca550fbf0dfb8f203ac7"
rows=data.decode().splitlines()
assert len(rows)==2871
full=0;least=[]
for row in rows:
    h,c=row.split()
    c=tuple(map(int,c))
    if any(c[1<<j]==0 for j in range(4)):continue
    full+=1
    low=set()
    f=int(h,16)
    while f:
        z=(f&-f).bit_length()-1;f&=f-1
        v=sum((z>>(2*i)&1)<<i for i in range(3))
        low.add(v|((1^(v.bit_count()&1))<<3))
    assert len(low)>=4
    if len(low)==4:
        assert low=={7,11,13,14}
        assert all(c[1<<j]==1 and c[15^(1<<j)]==2 for j in range(4))
        assert any(c[m]==c[15^m]==1 for m in (3,5,6))
        least.append((h,''.join(map(str,c))))
assert least==[('6000a06a000000','0112121211222221')]
print('ordinary four-mark exact joint types:',len(rows),'full-support',full)
print('only low-size-four orbit:',*least[0])
