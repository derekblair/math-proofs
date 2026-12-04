#!/usr/bin/env python3
"""Necessary 3-square hitting relaxation, exact for proving negative results.

If every removal set of size at most radius enables at most that
many new edges in the relaxation, no improved cube subgraph is
within the stated removal radius. A positive relaxation can still
violate a square containing three new edges, and is not a witness.
"""
from itertools import combinations,product
from pathlib import Path
import json,sys

n=8
edges=[(x,x^(1<<i)) for x in range(1<<n) for i in range(n) if not x>>i&1]
ind={e:k for k,e in enumerate(edges)}
def edge(a,b):return ind[tuple(sorted((a,b)))]
sqs=[]
for i,j in combinations(range(n),2):
    for x in range(1<<n):
        if x>>i&1 or x>>j&1:continue
        a,b,c=x^(1<<i),x^(1<<j),x^(1<<i)^(1<<j)
        sqs.append(tuple(edge(u,v) for u,v in [(x,a),(x,b),(a,c),(b,c)]))

def scan(source,rad):
    S={edge(*e) for e in source}
    cons={i:[] for i in range(len(edges)) if i not in S}
    for q in sqs:
        z=[e for e in q if e not in S]
        assert len(z) in (1,3)
        if len(z)==1:
            e=z[0]
            cons[e].append(tuple(1<<i for i in q if i!=e))
    data=[]
    for e,row in cons.items():
        if len(row)>rad:continue
        masks=[sum(x) for x in row]
        assert sum(v.bit_count() for v in masks)==(sum(masks)).bit_count()
        data.append((e,row,masks))
    seen=set()
    stats=[0,0,0]
    def recur(R):
        if R in seen:return None
        seen.add(R)
        stats[0]+=1
        k=R.bit_count()
        extra=rad-k
        enabled=[]
        todo=[]
        for e,row,masks in data:
            vv=[rr for rr,z in zip(row,masks) if not z&R]
            if not vv:
                enabled.append(e)
            elif len(vv)<=extra:
                todo.append((e,vv))
        if len(enabled)>k:
            return ([i for i in S if R>>i&1],enabled)
        if not todo or len(enabled)+len(todo)<=k+1:
            stats[1]+=1;return None
        for _,vv in todo:
            for cc in product(*vv):
                stats[2]+=1
                f=recur(R|sum(cc))
                if f is not None:return f
        return None
    R=recur(0)
    print('radius',rad,'candidate additions',len(data),'states, prunes, arcs',stats,
          'relaxed result',False if R is None else (len(R[0]),len(R[1])),flush=True)
    if R is not None:
        return R

if __name__=='__main__':
    for k,S in enumerate(json.loads(Path(__import__('os').environ.get('Q8_SOURCES','sources.json')).read_text())):
        print('public source',k,flush=True)
        for r in map(int,sys.argv[1:]):
            z=scan(S,r)
            if z is not None:
                Path(f'RELAXED-{k}-{r}.json').write_text(json.dumps(z))
