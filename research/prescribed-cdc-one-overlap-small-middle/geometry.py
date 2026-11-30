from itertools import product
from pathlib import Path
import re,sys
def key(r,m):
    T=[0]*16
    for i in range(6):
        j=((7>>i)&1) + 2*((57>>i)&1) + 4*((r>>i)&1) + 8*((m>>i)&1)
        T[j]+=1
    return min(tuple(T),tuple(T[i^4]for i in range(16)))
rows=re.findall(r'^PAT (\d+) (\d+) (\d+)$',Path(sys.argv[1]).read_text(),re.M)
k=int(sys.argv[2]) if len(sys.argv)>2 else 1
target={key(r,m)for r,m in product(range(64),range(1,64))
    if r.bit_count()==3 and m.bit_count()==k}
expected,ng=(12,3223) if k==1 else (24,3228)
got=[key(int(r),int(m))for r,m,_ in rows]
assert len(set(got))==len(got)==len(target)==expected and set(got)==target
assert sum(int(n)for _,_,n in rows)==ng
print('independent 4-role occupancy:',len(target),'geometries')
