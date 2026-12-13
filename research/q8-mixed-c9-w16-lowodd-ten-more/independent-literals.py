"""Directly recheck rejection reasons of the 146 archived crossing graphs."""
import ast
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

raw=Path(sys.argv[1]).read_text().splitlines()
squares=[]
for i,j in combinations(range(7),2):
    for w in range(128):
        if w&(1<<i|1<<j):continue
        a=w^1<<i
        b=w^1<<j
        c=a^1<<j
        squares.append({(w,a),(w,b),(a,c),(b,c)})
assert len(squares)==672
seen=set()
tot=Counter()
for line in raw:
    if not line.startswith('literal'): continue
    _,marker,kind,edges=line.split(' ',3)
    V=ast.literal_eval(edges)
    assert (marker,V) not in seen
    seen.add((marker,V))
    assert len(set(V))==9 and all(0<=a<b<128 and (a^b).bit_count()==1 for a,b in V)
    d=Counter(v for e in V for v in e)
    assert sum(x%2 for x in d.values())==14
    degree=sorted((x for x in d.values() if x>1),reverse=True)
    assert degree=={'5-star':[5],'4-star':[4],'joined33':[3,3],'separate33':[3,3]}[kind]
    profile=tuple(sorted(Counter((a^b).bit_length()-1 for a,b in V).values(),reverse=True))
    if 4*profile.count(4)+2*profile.count(3)>5:
        key='axis-loss multiplicity'
    elif kind!='5-star' and profile not in {(4,2,2,1),(4,2,1,1,1),(3,3,2,1),(3,2,2,2)}:
        key='nonstar parallel bound'
    else:
        assert sum(len(f.intersection(V))%2 for f in squares)>32
        key='coface'
    tot[key]+=1
assert tot=={'axis-loss multiplicity':4,'nonstar parallel bound':50,'coface':92}
print(len(seen), 'distinct literal crossing graphs:', sorted(tot.items()))
