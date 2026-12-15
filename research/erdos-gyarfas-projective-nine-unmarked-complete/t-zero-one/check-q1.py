from itertools import product
from math import comb
rows={}
for p,o,q in product(range(3),range(2),range(2)):
    if o*q:continue
    h=p+o+q
    rows[p,o,q]=set()
    for B,S,R,I in product(range(8),range(6),range(2),range(2)):
        if 2*B+3*S+5*R+2*p+4*o+5*q>15:continue
        D=-4+2*B-S-4*R+2*I+2*comb(h,2)
        C=-1+I+2*S-2*R+2*comb(h,2)+h*B
        if D>=7 and C>=6:
            assert R==0 and D<14 and p>0
            rows[p,o,q].add((B,S,I))
assert {k:v for k,v in rows.items() if v}=={
    (1,0,0):{(5,1,1),(6,0,1)},
    (1,0,1):{(4,0,1)},(1,1,0):{(4,0,1)},
    (2,0,0):{(4,0,1),(4,1,1),(5,0,0),(5,0,1)},
    (2,0,1):{(2,0,1),(3,0,0),(3,0,1)},
    (2,1,0):{(2,0,1),(2,1,1),(3,0,0),(3,0,1)},
}
assert all(-1+I+2*S+3<6 for B,S,I in rows[1,0,0])
assert all(-4+2*B-S+2*I+2==8 for k in [(1,0,1),(1,1,0)] for B,S,I in rows[k])
print('Nine-U T=1 Q=1: exact coarse integer rows:',sum(map(len,rows.values())))
