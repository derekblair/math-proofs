"""Direct three-line construction: compact arrays; no search input needed."""
from itertools import product
from pathlib import Path
import json

SYMBOL = """
012345678
120453786
201534867
345678012
453786120
534867201
678012345
786120453
867201534
"""

ROLE_D = """
012345678
207531864
420753186
678012345
864207531
186420753
345678012
531864207
753186420
"""

FIRST_E = """
012345678
754086132
683127054
560431287
321678405
478502316
106754823
847213560
235860741
"""

INTERNAL = [
['078 123 456', '024 168 357', '015 267 348', '036 147 258'],
['024 168 357', '015 267 348', '078 123 456', '036 147 258'],
['027 135 468', '045 126 378', '018 234 567', '036 147 258'],
]
SECOND_AND_THIRD = [
((3, 5, 8, 11), ['031827', '185763', '276348', '364251', '428106', '510672', '607584', '752430', '843015']),
((3, 6, 9, 12), ['173082', '416325', '740658', '658173', '082416', '325740', '504831', '837264', '261507']),
]

def build():
    z,d,e=[a.strip().split() for a in (SYMBOL,ROLE_D,FIRST_E)]
    T=[[]for _ in range(13)];first=[[]for _ in range(9)]
    for l in range(3):
        for c in range(4):
            for t in INTERNAL[l][c].split():
                T[c].append(tuple(9*l+int(i) for i in t))
    index={}
    for x,y in product(range(9),repeat=2):
        role=4+int(d[x][y])
        t=(x,y+9,int(z[x][y])+18)
        T[role].append(t)
        first[int(e[x][y])].append(t)
        assert (role,x) not in index
        index[role,x]=t
    R=[first]
    for exclude,packets in SECOND_AND_THIRD:
        S=[]
        roles=sorted(set(range(4,13))-set(exclude))
        for row in packets:
            cross=[index[r,int(x)]for r,x in zip(roles,row,strict=True)]
            T0=list(cross)
            for l in range(3):
                left=set(range(9*l,9*l+9))-{t[l]for t in cross}
                assert len(left)==3
                T0.append(tuple(sorted(left)))
            S.append(T0)
        R.append(S)
    P={tuple((r*next(q for q in x if q))%3 for r in x)
       for x in product(range(3),repeat=3) if any(x)}
    normals=[(0,0,1),(0,1,0),(0,1,1)]
    dot=lambda a,b:sum(x*y for x,y in zip(a,b))%3
    S=[{p for p in P if not dot(p,l)}for l in normals]
    role_indices=[tuple(range(4)),*(i for i,_ in SECOND_AND_THIRD)]
    labels=[None]*13;labels[3]=(1,0,0)
    for M,N in zip(role_indices,S):
        for a,p in zip(sorted(set(M)-{3}),sorted(N-{(1,0,0)}),strict=True):labels[a]=p
    for a,p in zip((i for i,t in enumerate(labels)if t is None),sorted(P-set.union(*S)),strict=True):
        labels[a]=p
    out={'parallel':[sorted(C)for C in T], 'labels':labels, 'lines':normals,
         'orthogonal':[[sorted(C)for C in Q]for Q in R]}
    return json.loads(json.dumps(out))
if __name__=='__main__':
    W=build()
    other=json.loads(Path('THREE-WITNESS.json').read_text())
    assert W==other
    print('PASS compact three-line arrays regenerate the full literal witness exactly')
