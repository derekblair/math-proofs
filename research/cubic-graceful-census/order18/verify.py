"""Independently check corpus membership and each positive graceful witness."""
import sys
from collections import Counter
from pathlib import Path
from itertools import zip_longest


def parse(g):
    n=ord(g[0])-63
    assert 4<=n<=22 and n%2==0
    bits=''.join(f'{ord(c)-63:06b}' for c in g[1:])
    assert len(bits)//6==(n*(n-1)//2+5)//6 and all(v in '01' for v in bits)
    edges=[]; nbr=[set() for _ in range(n)]; j=0
    for b in range(1,n):
        for a in range(b):
            if bits[j]=='1':
                edges.append((a,b));nbr[a].add(b);nbr[b].add(a)
            j+=1
    assert not any(bit=='1' for bit in bits[j:])
    assert all(len(x)==3 for x in nbr)
    todo=[0]; seen={0}
    for a in todo:
        for b in nbr[a]-seen:
            seen.add(b);todo.append(b)
    assert len(seen)==n
    return n,edges


def verify(corpus, cert):
    seen=set()
    for lineno,(g,row) in enumerate(zip_longest(corpus,cert),1):
        assert g and row, f'length mismatch at {lineno}'
        g=g.strip()
        token,*labs=row.split()
        assert token==g and g not in seen, f'duplicate/mismatch at {lineno}'
        seen.add(g)
        n,edges=parse(g)
        labels=[int(l) for l in labs]
        assert len(labels)==n and len(set(labels))==n and all(0<=x<=len(edges) for x in labels)
        assert Counter(abs(labels[a]-labels[b]) for a,b in edges)==Counter(range(1,len(edges)+1))
        yield n,edges,labels


if __name__=='__main__':
    with open(sys.argv[1]) as x,open(sys.argv[2]) as y:
        count=sum(1 for _ in verify(x,y))
    print(f'independently verified aligned witness rows: {count}')
    if len(sys.argv)>3:
        assert count==int(sys.argv[3])
