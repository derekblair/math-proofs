"""Replay D20 claims without SciPy. Python 3.10+ standard library only."""
import json,gzip,base64,hashlib
from pathlib import Path
from collections import Counter
from itertools import combinations,combinations_with_replacement,permutations
from functools import cache
D=Path(__file__).resolve().parent
B=json.loads((D/'local-data.json').read_bytes())
charts={int(k):v for k,v in B['charts'].items()}
links=B['marked8']
data=gzip.decompress(base64.b64decode((D/'d20-certified-rays.json.gz.base64').read_bytes()))
assert hashlib.sha256(data).hexdigest()=='ae65690c1b4f1d6856bd159706e4b233e5af336797366ca8148d608d27b08466'
rays=json.loads(data)
@cache
def atlas(d,p):
    profiles=set()
    for k,E in enumerate(links):
        if p=='all' and len(E)!=12:continue
        if p=='policy432' and (k,d) in {(0,4),(1,4),(3,3),(4,2),(5,2)}:continue
        f={frozenset(p) for p in E}
        for v in range(8):
            N=set(x for x in range(8) if frozenset((x,v)) in f)
            if len(N)!=d:continue
            W=set(range(8))-{v}-N
            for D in permutations(N):
                marks=tuple(sorted(sum(2**j for j,x in enumerate(D) if frozenset((x,w)) in f) for w in W))
                profiles.add(marks)
    return profiles


def replay(mode):
    ct=Counter(); allkeys=set()
    R=rays[mode]; bank={(r,tuple(D),z):i for r,D,z,i in R['rows']}
    assert len(bank)==len(R['rows'])
    for r,C in charts.items():
        if mode=='policy432' and r not in (19,35):continue
        N={u:[i for i in range(9) if s>>i&1] for u,s in enumerate(C)}
        for n in (0,1,2):
          for D in combinations_with_replacement(range(9),n):
           sat=set(range(9))-set(D);P={u:atlas(len(N[u]),mode) for u in sat}
           local={u:sorted({v for p in rows for v in p}) for u,rows in P.items()}
           ids={p:j+11 for j,p in enumerate(sorted((u,d) for u in local for d in local[u]))}
           for z in {-1,9,*D}:
            allkeys.add((r,D,z))
            i=bank[r,D,z]; ct['empty' if i<0 else 'ray']+=1
            if i<0:
                assert not all(P.values());continue
            assert all(P.values())
            y= [0]*(len(ids)+11)
            for j,w in R['prototypes'][i]:
                assert 0<=j<len(y)
                y[j]=w
            quad=int(z==-1)
            charge=sum(y[u]*(1 if u in sat else 7-len(N[u])+D.count(u)-int(u==z))
                       for u in range(9))+17*y[9]+quad*y[10]
            assert charge<0
            for u,Q in P.items():
                for p in Q:
                    assert y[u]>=sum(y[ids[u,k]] for k in p)
            for n0 in range(3,4+quad):
              for k in range(max(0,n0-3),n0+1):
               for V in combinations(range(9),k):
                mask={u:sum(1<<j for j,v in enumerate(N[u]) if v in V) for u in V if u in sat}
                if not all((u,k) in ids for u,k in mask.items()):continue
                C=y[9]+int(n0==4)*y[10]+sum(y[u] for u in V if u not in sat)
                C+=sum(y[ids[u,k]] for u,k in mask.items())
                assert C>=0
    assert allkeys==set(bank)
    expected={'all':(2400,358,2042),'policy432':(400,358,42)}[mode]
    assert (len(allkeys),ct['empty'],ct['ray'])==expected
    print(mode,len(allkeys),dict(ct))

if __name__=="__main__":
    replay("all")
    replay("policy432")
