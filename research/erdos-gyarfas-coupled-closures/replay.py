from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'erdos-gyarfas-disconnected-exterior'))
from fixed_paths import solve, dyadic

def offsets(k, edges, ports):
    g = [[] for _ in range(k+4)]
    raw = [(u,v,1,0) for u,v in edges] + [(u,k+i,1,0) for i,u in enumerate(ports)]
    raw += [(k,k+1,0,1),(k+2,k+3,0,2)]
    for u,v,w,flag in raw:
        g[u].append((v,w,flag))
        g[v].append((u,w,flag))
    assert all(len(g[u])>=2 for u in range(k))
    assert sum(len(g[u])==2 for u in range(k))<=1
    result=[set() for _ in range(4)]
    for s in range(k+4):
        def dfs(v,seen,dist,mask):
            for u,w,b in g[v]:
                if u==s:
                    if len(seen)>=3:
                        result[mask|b].add(dist+w)
                elif u>s and u not in seen:
                    dfs(u,seen|{u},dist+w,mask|b)
        dfs(s,{s},0,0)
    return tuple(tuple(sorted(m)) for m in result)

check = [
    (3, ((0,1),(0,2)), (1,2,1,2), ((),(4,),(4,),(4,))),
    (2, ((0,1),), (0,1,0,1), ((),(3,),(3,),(4,))),
    (5, ((0,3),(0,4),(1,2),(1,4),(2,3)), (0,3,1,2), ((5,),(3,6),(3,6),(7,))),
    (5, ((0,1),(0,4),(1,2),(1,3),(2,3)), (2,4,3,4), ((3,),(5,6),(5,6),(5,6))),
    (5, ((0,1),(0,4),(1,2),(1,3),(2,3)), (0,4,2,4), ((3,),(3,),(5,6),(6,7))),
]
for k,e,p,result in check:
    assert offsets(k,e,p)==result
A=(4,6,15,16,17,18,19,20,21,22,23,25)
B=(7,12,14,15,16,21,23,25)
assert [(x,y) for x in A for y in B if dyadic(x+y+7)]==[(4,21),(18,7)]
for n,L in [(23,18),(24,18),(25,18),(24,21),(25,21),(26,21)]:
    counts, hard = solve(n,L,(7,12,14,16) if L==18 else (4,6,15))
    assert not counts and not hard, (n,L,counts,hard)
