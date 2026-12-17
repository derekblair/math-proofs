#!/usr/bin/env python3
"""No-search completion of the residual 1111 edge cover."""
from collections import Counter
from itertools import product,combinations
from pathlib import Path
import json,sys
from catalogue import pairs,validate,exact,canonical,PERM4
def forced(g):
    assert validate(g)
    adj={}
    for (a,b),cols in zip(pairs,g):
        ab=[set() for i in range(4)]
        ba=[set() for i in range(4)]
        for j,c in enumerate(cols):
            for i in range(4):
                if c>>i&1:ab[i].add(j);ba[j].add(i)
        adj[a,b]=ab;adj[b,a]=ba
    # For every color-0 point consider its two neighbors in each other color.
    Q=[]
    for i in range(4):
        for j,k,l in product(adj[0,1][i],adj[0,2][i],adj[0,3][i]):
            if k in adj[1,2][j] and l in adj[1,3][j] and l in adj[2,3][k]:Q.append((i,j,k,l))
    assert len(Q)<=32
    counter=Counter((a,b,w[a],w[b]) for w in Q for a,b in pairs)
    need=Counter((a,b,i,j) for a,b in pairs for i in range(4) for j in adj[a,b][i])
    return sorted(Q) if counter==need else None
def graph_of_sample(row):
    used=set()
    for z in row['lines']:
        if z['kind']!='0112':continue
        u,v=z['points'][2:]
        assert u//4 != v//4
        assert tuple(sorted((u,v))) not in used
        used.add(tuple(sorted((u,v))))
    return tuple(tuple(sum(1<<i for i in range(4) if (4*a+i,4*b+j) not in used) for j in range(4)) for a,b in pairs)
if __name__=='__main__':
    C=[tuple(map(tuple,json.loads(line)['columns'])) for line in Path('CATALOGUE.log').read_text().splitlines() if line.startswith('{')]
    assert len(C)==len(set(C))==152 and all(forced(g) is not None for g in C)
    tests=set()
    for g in C:
        for k in range(6):
            for p in PERM4:tests.add(g[:k]+(tuple(g[k][i] for i in p),)+g[k+1:])
    known=set(C);cases=Counter()
    for g in sorted(tests):
        outcome=forced(g)
        n=exact(g)
        assert n in (0,1)
        assert bool(n)==(outcome is not None)==(canonical(g) in known)
        cases[int(n)]+=1
    print('one-pair literal perturbations',len(tests),'positive',cases[1],'negative',cases[0])
    if len(sys.argv)==2:
        j=0
        for line in Path(sys.argv[1]).read_text().splitlines():
            row=json.loads(line)
            if row['status']!='exterior':continue
            g=graph_of_sample(row);out=forced(g)
            data=sorted(tuple(u%4 for u in sorted(r['points'])) for r in row['lines'] if r['kind']=='1111')
            assert out==data and canonical(g) in known and exact(g)==1
            j+=1
        assert j==10
        print('archived triangle-model positive fixture reconstructions',j)
