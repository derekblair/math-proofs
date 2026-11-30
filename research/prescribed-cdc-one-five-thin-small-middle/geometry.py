#!/usr/bin/env python3
from pathlib import Path
import sys,re
k,s=map(int,sys.argv[2:])
rows=re.findall(r'^PAT (\d+) middle (\d+) env (\d+) thin ghost (\d+) rich (\d+)$',Path(sys.argv[1]).read_text(),re.M)
# Mark 0 is the left singleton. At the opposite end remember which
# group contains 0. An orbit is specified by group sizes and the
# distribution of middle marks over 0, its group excluding 0, and
# the disjoint group.
def code(r,m):
    a=r if r&1 else 63^r
    return a.bit_count(),int(bool(m&1)),(m&(a^1)).bit_count(),(m&(63^a)).bit_count()
want={code(r,m)for r in range(64)if r.bit_count()==k for m in range(64)if m.bit_count()==s}
found=[code(int(r),int(m))for r,m,*_ in rows]
assert len(found)==len(set(found))==len(want) and set(found)==want
assert all(int(g)==0 for _,_,_,g,_ in rows)
if k==2 and s==1:
    assert [int(u)for r,_,_,_,u in rows if int(r)&1]==[0,0,0]
print('independent geometry:',k,s,len(want),'placements')
