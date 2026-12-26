#!/usr/bin/env python3
from itertools import combinations
from pathlib import Path
import subprocess
import sys

P=11
V=range(12)
EDGES=tuple(combinations(V,2))
INDEX={e:i for i,e in enumerate(EDGES)}

def pairings(V):
    if not V:
        yield ()
        return
    x,*R=V
    for i,y in enumerate(R):
        for S in pairings(R[:i]+R[i+1:]):
            yield ((x,y),)+S

def distance(x,y):
    return min((x-y)%P,(y-x)%P)

def starters():
    all_pairs=list(pairings(list(range(1,P))))
    assert len(all_pairs)==945
    raw=[S for S in all_pairs if sorted(distance(x,y)for x,y in S)==[1,2,3,4,5]]
    assert len(raw)==25
    def mult(S,a):
        return tuple(sorted(tuple(sorted((x*a%P,y*a%P)))for x,y in S))
    return sorted({min(mult(S,a)for a in range(1,P))for S in raw})

def shift_edge(e,t):
    return tuple(sorted(P if x==P else (x+t)%P for x in e))

def color_classes(S):
    M=[tuple(shift_edge(e,t)for e in S+((0,P),))for t in range(P)]
    assert set(e for block in M for e in block)==set(EDGES)
    assert all(sorted(x for e in block for x in e)==list(V) for block in M)
    return M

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

def shift(G,t):
    out=[1<<INDEX[shift_edge(e,t)]for e in EDGES]
    return tuple(sum(out[i]for i in range(66)if (z>>i)&1) for z in G)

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

def main(path):
    reps=starters()
    assert len(reps)==5
    for k,S in enumerate(reps):
        F=factors(color_classes(S),0)
        A=partitions(F,0)
        B=[shift(g,1)for g in A]
        C=[shift(g,2)for g in A]
        links=join(path,A,B)
        assert all(compatible(matrix(A[i],B[j]))for i,j in links)
        paths=[(i,j,k)for i,j in links for h,k in links if h==j]
        assert all(compatible(matrix(B[j],C[k]))for _,j,k in paths)
        matrices=[matrix(A[i],C[k])for i,_,k in paths]
        passed=sum(compatible(M)for M in matrices)
        assert passed==0
        print(S,len(F),len(A),len(links),len(paths),passed)
        for indices,M in zip(paths,matrices):print(indices,M)
if __name__=='__main__':main(str(Path(sys.argv[1]).resolve()))
