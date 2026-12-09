#!/usr/bin/env python3
"""Independently normalize every placement by all maps to the three anchors."""
import collections,functools,itertools,sys
@functools.lru_cache(None)
def mapper(j,k,e):
    rem=[x for x in range(8) if x not in (j,k,e)]
    tab=[]
    for a,b in ((j,k),(k,j)):
        for tail in itertools.permutations(rem):
            # Coordinates of the source mapped to successive output bits.
            order=(a,b,e,*tail)
            trans=bytes(sum(((x>>s)&1)<<i for i,s in enumerate(order)) for x in range(256))
            assert trans[1<<e]==4 and trans[(1<<j)^(1<<k)]==3
            tab.append(trans)
    return tab
count=collections.Counter()
for row in open(sys.argv[1]):
    st,ev=row.split(':')
    H=list(map(int,st.split()))
    a,b=next((x,y) for x,y in itertools.combinations(H,2) if (x^y).bit_count()==2)
    delta=a^b
    j,k=[i for i in range(8) if delta>>i&1]
    for x in map(int,ev.split()):
        h=a if (a^x).bit_count()==1 else b
        e=(h^x).bit_length()-1
        assert h^x==1<<e and e not in (j,k)
        # Relative-coordinate conversion sends h to bitmask 1.
        lo=min(bytes(sorted(1^tab[y^h] for y in H)) for tab in mapper(j,k,e))
        count[lo]+=1
assert len(count)==649 and sum(count.values())==1450
for support,m in sorted(count.items()):
    print(' '.join(map(str,support)),':',m)
