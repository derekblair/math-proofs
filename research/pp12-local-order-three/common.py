#!/usr/bin/env python3
from itertools import combinations
from pathlib import Path
import subprocess
import sys

P=11
V=range(12)
EDGES=tuple(combinations(V,2))
INDEX={e:i for i,e in enumerate(EDGES)}

def factors(M,j):
    bins=[[(u,v,1<<INDEX[u,v]) for u,v in cls if j not in (u,v)]for cls in M]
    need=[2]*(P+1);need[j]=0
    out=[]
    def dfs(todo,z):
        if not todo:
            assert not any(need)
            out.append(z)
            return
        options=[[(u,v,e)for u,v,e in bins[i]if need[u] and need[v]] for i in todo]
        k=min(range(len(todo)),key=lambda i:len(options[i]))
        for u,v,e in options[k]:
            need[u]-=1;need[v]-=1
            dfs(todo[:k]+todo[k+1:],z|e)
            need[u]+=1;need[v]+=1
    dfs(list(range(P)),0)
    assert len(set(out))==len(out)
    return sorted(out)

def partitions(F,j):
    edges=[1<<i for i,e in enumerate(EDGES)if j not in e]
    bins={e:[z for z in F if e&z]for e in edges}
    out=[]
    def dfs(todo,chosen):
        if not todo:
            assert len(chosen)==5
            out.append(tuple(sorted(chosen)))
            return
        x=todo
        opts=None
        while x:
            e=x&-x;x^=e
            cand=[z for z in bins[e] if z&todo==z]
            if not cand:return
            if opts is None or len(cand)<len(opts):opts=cand
        for z in opts:dfs(todo^z,chosen+[z])
    dfs(sum(edges),[])
    assert len(set(out))==len(out)
    return sorted(out)

def join(path,A,B):
    data=[]
    for P in (A,B):
        data.append(str(len(P)))
        data.extend(' '.join(str(z) for x in G for z in (x>>64,x&((1<<64)-1)))for G in P)
    run=subprocess.run([path],input='\n'.join(data)+'\n',text=True,capture_output=True,check=True)
    links=[tuple(map(int,s.split()))for s in run.stdout.splitlines()]
    assert len(links)==len(set(links))
    return links

def matrix(g,h):
    return [[(x&y).bit_count()for y in h]for x in g]

def compatible(B):
    pattern=[1,2,2,2,2]
    return all(sorted(row)==pattern for row in B) and all(sorted(col)==pattern for col in zip(*B))

