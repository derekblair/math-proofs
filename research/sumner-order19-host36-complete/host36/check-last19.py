#!/usr/bin/env python3
"""Independent score/heart control for five exact host36 terminal rows."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
import json,sys
K=SourceFileLoader('n19_hall','hall-heart19.py').load_module()
p=Path(sys.argv[1])
sets={12:{(14992,37449)},14:{(452,37440),(621,18720),(809,9360),(810,17552)}}
found={12:set(),14:set()}
N=19;m=36
for x in map(json.loads,(p/'NARROW7-OPEN.ndjson').read_text().splitlines()):
    l,j,b=x['leaf'],x['j'],x['m']
    assert (j,b) in sets[l] and (j,b) not in found[l]
    assert x['start']+x['i']==j
    found[l].add((j,b))
    A=K.tree((p/f'SK{l}.txt').read_text().splitlines()[j],b)
    H=[u for u in range(N) if len(A[u])>1]
    p0,=[v for v in H if all(A[v].get(u)==1 for u in H if u!=v)]
    assert len(H)==N-l and len(H)>2
    d={u:0 for u in H}
    for v in range(N):
      if len(A[v])==1:
        u,=A[v].keys()
        assert A[v][u]==1
        d[u]+=1
    S=K.spectrum(A)
    assert S and all(0<=s<m for s in S)
    print(l,j,b,'key',x['key'],'score',S,'center',p0,'incoming leaves',d)
    if l==14:
        low=[s for s in S if s<N-1]
        high=[s for s in S if s>=N-1]
        assert low and all(s<=5 for s in low)
        assert high and min(high)>=21
        assert len(H)-1==4 and m-(2*max(low)+1)>=2*(len(H)-1)+1
        assert min(high)>N-2
    else:
        assert min(S)==N-2==17 and len(H)==7 and d[p0]==0
        assert all(d[u]==2 for u in H if u!=p0)
        # Exterior mass at least 11 for each of six anchors.
        assert min(S)-(len(H)-1)==11
        # Every proper all-type subset asks <=10. If full union <=11,
        # then each anchor has ALL 6 other heart vertices as predecessors.
        assert 17-(l-1)==len(H)-1
assert found==sets
print('PASS exact terminal five host36 rows')
