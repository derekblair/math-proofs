from math import comb, prod
from collections import defaultdict
from itertools import product
from pathlib import Path
import sys

charts=Path(sys.argv[1]).read_text().splitlines()
old=Path(sys.argv[2]).read_text().splitlines()[1:]
new=Path(sys.argv[3]).read_text().splitlines()
assert len(charts)==len(old)==len(new)==10
ncheck=0
for ch,o,n in zip(charts,old,new):
    r,j,*S=map(int,ch.split())
    R,J,D,_m,unary,universe=map(int,o.split())
    assert (r,j)==(R,J)
    a,b,d,num,full,den,_checks=map(int,n.split())
    assert (a,b,d,num,den)==(r,j,D,unary,universe) and 0<full<=num
    if d>2:
        continue
    q=1<<(7-r)
    Q=tuple(range(q))
    N=1<<d
    cap=1<<(r-d)
    ds=[x for x in range(1,1<<r) if sum(1-2*((x&z).bit_count()%2) for z in S) in (-6,6)]
    assert len(ds)==d
    shr=[0]*N
    for h in range(N):
        v=0
        for i,x in enumerate(ds):
            if h>>i&1:v^=x
        shr[h]=9-abs(sum(1-2*((v&z).bit_count()%2) for z in S))
    banks=[]
    for i in Q:
        size=16//q+(i==0)
        bank=defaultdict(list)
        for pt in product(range(min(cap,size)+1),repeat=N):
            if sum(pt)!=size: continue
            w=tuple(sum(c*(1-2*((x&y).bit_count()%2)) for x,c in enumerate(pt))
                    for y in range(N))
            key=tuple(w[1<<e] for e in range(d))
            if any(abs(v)>3 for v in key):continue
            bank[key].append((w,prod(comb(cap,v) for v in pt)))
        banks.append(bank)
    z=0
    for keys in product(*(tuple(b) for b in banks)):
        if not all(sum(keys[x][e]*(1-2*((x&y).bit_count()%2)) for x in Q) in (1,-3)
                   for e in range(d) for y in Q):continue
        for rows in product(*(b[k] for b,k in zip(banks,keys))):
            ok=True
            for y in Q:
                for e in range(1,N):
                    w=sum(rows[x][0][e]*(1-2*((x&y).bit_count()%2)) for x in Q)
                    ok &= abs(w)<=shr[e] and w%4==1
            if ok:z+=prod(row[1] for row in rows)
    assert z==full*cap,(r,j,z,full,cap)
    ncheck+=1
print('singleton-only counts match prior source:',len(new))
print('independent direct full-span controls:',ncheck)
