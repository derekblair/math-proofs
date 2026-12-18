from itertools import combinations
from functools import lru_cache
import sys
V=tuple(range(12))
E=tuple((u,v) for v in V for u in range(v))
index={e:i for i,e in enumerate(E)}

@lru_cache(None)
def matching(part):
    if part==0:return (0,)
    i=(part&-part).bit_length()-1
    return tuple((1<<index[i,j])^tail for j in range(i+1,12)if part>>j&1
                 for tail in matching(part^(1<<i)^(1<<j)))

def pows(P):
    p=[i for i in V]
    for k in range(8):
        yield p
        p=[P[x]for x in p]

def setbits(z):
    while z:
        b=z&-z
        z^=b
        yield b.bit_length()-1

def solve(c,tail):
    P=list(range(1,8))+[0]+list(tail)
    Trans=[[1<<index[tuple(sorted((p[u],p[v])))]for u,v in E]for p in pows(P)]
    Ms=matching((1<<12)-1)
    assert len(Ms)==10395
    packs=[]
    for z in Ms:
        orbit=tuple(sorted({sum(tab[i]for i in setbits(z)) for tab in Trans}))
        if z!=orbit[0]:continue
        mask=0
        for zz in orbit:
            if zz&mask:break
            mask|=zz
        else:packs.append((mask,orbit))
    buckets=[[(mask,O)for mask,O in packs if mask>>i&1]for i in range(66)]
    out=[]
    def dfs(todo,acc):
        if not todo:
            M=tuple(sorted(tuple(sorted(E[i]for i in setbits(z)))for z in acc))
            assert len(M)==11 and sorted(e for A in M for e in A)==sorted(E)
            out.append(M)
            return
        i=(todo&-todo).bit_length()-1
        for mask,O in buckets[i]:
            if mask&todo==mask:
                dfs(todo^mask,acc+O)
    dfs((1<<66)-1,())
    assert len(out)==len(set(out))
    print(c,len(packs),len(out),file=sys.stderr)
    for M in sorted(out):
        print(c,*(u for f in M for e in f for u in e))
for c,P in enumerate(((9,10,11,8),(9,8,11,10),(9,8,10,11),(8,9,10,11))):
    solve(c,P)
