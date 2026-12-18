"""Enumerate every signed fixed inactive half for the three transverse K14/q3 modes."""
from itertools import combinations, product
from pathlib import Path
from sys import argv
tag,*v=Path(argv[1]).read_text().split()
assert tag=='rep' and len(v)==128
F,A=([int(x) for x in v[:64]],[int(x) for x in v[64:]])
def chi(x,y): return 1-2*((x&y).bit_count()&1)
assert A==[2*sum(F[x]*chi(x,y) for x in range(64)) for y in range(64)]
fixed=[x for x in range(64) if F[x]]
optional=[x for x in range(64) if not F[x]]
sgn=lambda x: int(x in (6,-2,-10,-18))-int(-x in (6,-2,-10,-18))
W=[[chi(x,y) for x in range(64)] for y in range(64)]
for p,a in [(11,0),(11,1),(13,2)]:
    n,b=14-p,3-a
    m=p-a
    rows=[]
    for y in range(64):
        npos=sum(F[x]*W[y][x]==1 for x in fixed)
        lo=max(0,m-(len(fixed)-npos))
        hi=min(m,npos)+a
        allow=set()
        for d in range(-n,n+1,2):
            for j in range(lo,hi+1):
                c=2*j-p
                s=sgn(A[y]-3*(c+d))
                if s and sgn(-3*(c-d))==s:
                    allow.add(d)
                    break
        rows.append((allow,W[y]))
    rows.sort(key=lambda e:len(e[0]))
    tested=kept=0
    with (Path(argv[2])/f'p{p}-a{a}-independent-bank.tsv').open('w') as out:
        for U in combinations(fixed,n-b):
            residual=[sum(F[x]*w[x] for x in U) for _,w in rows]
            for Z in combinations(optional,b):
                for ss in product((-1,1),repeat=b):
                    tested+=1
                    if all(r+sum(s*w[x] for x,s in zip(Z,ss,strict=True)) in ok
                           for r,(ok,w) in zip(residual,rows,strict=True)):
                        kept+=1
                        print(*(f'{x}:{s}' for x,s in sorted(zip((*U,*Z),(*(F[x] for x in U),*ss),strict=True))),file=out)
    print(f'p={p} a={a} inactive={n} inactive-zero={b} tested={tested} retained={kept}')
