"""Independent exact replay of H13 whole-slot contradictions and fifth slots."""
from itertools import combinations,permutations
from collections import Counter
from functools import cache
from fractions import Fraction
from pathlib import Path
import json,sys
ROOT=Path(__file__).resolve().parent
data=json.loads((ROOT/'local-data.json').read_text())
CH={int(r):v for r,v in data['charts'].items()}
links=data['marked8']
ALLOWED={0:{2,4},1:{3,4},3:{2,3},4:{2,3},5:{2}}
bank={(r,z):x for r,_,z,x in json.load(open(ROOT/'h13-mixed-cert.json'))}
halves={int(r):y for r,y in json.load(open(ROOT/'h13-half-rays.json')).items()}

@cache
def atlas(d):
    out=set()
    for kind,E in enumerate(links):
        if d in ALLOWED.get(kind,()):continue
        E={frozenset(a) for a in E}
        for w in range(8):
            N=[v for v in range(8) if frozenset((w,v)) in E]
            if len(N)!=d:continue
            T=set(range(8))-{w}-set(N)
            for F in permutations(N):
                M=tuple(sorted(sum(2**j for j,v in enumerate(F) if frozenset((v,x)) in E) for x in T))
                out.add((kind,M))
    return out

def replay(r,z,coeff,lower):
    N=[[v for v in range(9) if v!=u and CH[r][u]>>v&1] for u in range(9)]
    U=[atlas(len(S)) for S in N]
    if coeff is None:
        assert not all(U)
        return
    P={u:sorted({x for _,s in V for x in s}) for u,V in enumerate(U)}
    labels=sorted((u,x) for u,V in P.items() for x in V)
    n=len(labels);I={key:i+11 for i,key in enumerate(labels)}
    c=list(map(Fraction,coeff));assert len(c)==n+11
    # Conventions: lower cert uses A'c<=local objective for each column;
    # a Farkas ray uses A'c>=0, with negative resource sum.
    for u,V in enumerate(U):
        for k,M in V:
            y=c[u]-sum(c[I[u,p]] for p in M)
            cost=int(k==5 and len(N[u])==3 and sum(x.bit_count() for x in M)==5)
            assert y<=cost if lower else y>=0
    for size in ((3,4) if z==-1 else (3,)):
      for m in range(size-3,size+1):
       for S in combinations(range(9),m):
        keys=[(u,sum(1<<j for j,v in enumerate(N[u]) if v in S)) for u in S]
        if not all(k in I for k in keys):continue
        y=c[9]+int(size==4)*c[10]+sum(c[I[k]] for k in keys)
        assert y<=0 if lower else y>=0
    total=sum(c[:9])+17*c[9]+int(z==-1)*c[10]
    assert total==Fraction(14,3) if lower else total<0

cnt=Counter();assert set(bank)=={(r,z) for r in CH for z in (-1,9)}
assert set(halves)=={1,38}
for (r,z),item in bank.items():
    if item[0]=='ray':replay(r,z,item[1],False);cnt['ray']+=1
    elif item[0]=='empty':replay(r,z,None,False);cnt['empty']+=1
    else:
        assert (r,z) in ((1,-1),(38,-1)) and item[0]=='feasible'
        replay(r,z,halves[r],True);cnt['lower14/3']+=1
print('H13 certificates',dict(cnt))
