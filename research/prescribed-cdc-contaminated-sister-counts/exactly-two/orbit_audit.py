"""Independent orbit deletion for the six ordered roles, terminal pair unordered."""
from itertools import permutations,combinations
from pathlib import Path
import sys

def graph(mode):
    return tuple(e for e in combinations(range(5),2)
                 if e not in ((0,1),(0,2) if mode&1 else (2,3)))
G=graph(0)
def role_maps(mode):
    G=graph(mode);A=[]
    for P in permutations(range(5)):
        E=tuple(tuple(sorted((P[a],P[b]))) for a,b in G)
        if set(E)==set(G):A.append(tuple(G.index(e) for e in E))
    assert len(A)==(4 if mode&1 else 8)
    return A

def canon(t):
    return t[:6]+tuple(sorted(t[6:]))
def check(path=None,mode=0):
    A=role_maps(mode);g=len(A)
    q=sorted({canon(p) for p in permutations(range(8))})
    assert len(q)==20160
    unseen=set(q);C=[]
    for t in q:
        if t not in unseen:continue
        D={canon(tuple(a[i] for i in t)) for a in A}
        assert len(D)==g and t==min(D) and D<=unseen
        unseen-=D;C.append(t)
    assert len(C)==20160//g and not unseen
    if path:
        lines=Path(path).read_text().splitlines()
        k=64 if mode&2 else 233
        assert len(lines)==k+len(C)+1
        assert [tuple(map(int,t.split())) for t in lines[k:-1]]==C
    print(len(C),'independent',g,'-member ordered role orbits; terminal pair unordered')
if __name__=='__main__':check(sys.argv[1] if len(sys.argv)>1 else None,int(sys.argv[2]) if len(sys.argv)>2 else 0)
