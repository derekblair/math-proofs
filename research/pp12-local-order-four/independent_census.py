"""Check raw counts on the 66 physical edges and cover them by disjoint rep orbits."""
from itertools import permutations, product
from functools import lru_cache
import sys
V=tuple(range(12))
E=tuple((u,v)for v in V for u in range(v))
ei={e:i for i,e in enumerate(E)}
T=[([4]*3),([4,4,2,2]),([4,4,2,1,1]),([4,4,1,1,1,1])]
RAW=[70784,4608,18688,69120]

@lru_cache(None)
def pairings(z):
    if not z:return (0,)
    a=z&-z; i=a.bit_length()-1
    return tuple((1<<ei[i,j])|m for j in range(i+1,12)if z>>j&1
                 for m in pairings(z^a^(1<<j)))

def bits(z):
    while z:
        b=z&-z;z^=b
        yield b.bit_length()-1

def blocks(t):
    return [tuple(range(sum(t[:i]),sum(t[:i+1])))for i in range(len(t))]

def perm(cs):
    return tuple(x for B in cs for x in B[1:]+B[:1])

def transpose(p):
    return [1<<ei[tuple(sorted((p[u],p[v])))]for u,v in E]

def trans(z,tab):
    return sum(tab[i]for i in bits(z))

def orbits(cs):
    g=perm(cs);p=V
    tables=[]
    for _ in range(4):
        tables.append(transpose(p))
        p=tuple(g[x]for x in p)
    assert p==V
    array=pairings((1<<12)-1)
    assert len(array)==10395
    packs=[]
    for m in array:
        O=tuple(sorted({trans(m,t)for t in tables}))
        if m!=O[0]:continue
        covered=0
        for x in O:
            if x&covered:break
            covered|=x
        else:packs.append((covered,O))
    return packs

def normalizer(cs):
    n=len(cs)
    for pi in permutations(range(n)):
        if any(len(cs[i])!=len(cs[pi[i]]) for i in range(n)):continue
        for a in (1,3):
            for ss in product(*(range(len(B))if i else range(1) for i,B in enumerate(cs))):
                yield tuple(cs[pi[i]][(a*k+ss[i])%len(B)]for i,B in enumerate(cs)for k in range(len(B)))

def coverage(reps,cs,packs):
    inv={m:i for i,(_,O)in enumerate(packs)for m in O}
    moves=[]
    for p in normalizer(cs):
        t=transpose(p)
        q=tuple(inv[trans(O[0],t)]for _,O in packs)
        assert len(set(q))==len(packs)
        moves.append(q)
    seen=set()
    total=0
    for S in reps:
        assert len(S)==11 and len(set(S))==11
        assert sum(x.bit_count() for x in S)==66
        assert len({j for x in S for j in bits(x)})==66
        z={inv[x]for x in S}
        assert {m for i in z for m in packs[i][1]}==set(S)
        orbit={tuple(sorted(q[i]for i in z))for q in moves}
        k=min(orbit)
        assert k not in seen
        seen.add(k)
        total+=len(orbit)
    return total,len(seen)

def read(path):
    reps=[[]for _ in T]
    for row in open(path):
        c,*r=map(int,row.split())
        assert len(r)==132
        S=[]
        for i in range(0,len(r),12):
            r0=r[i:i+12]
            assert sorted(r0)==list(V)
            S.append(sum(1<<ei[tuple(sorted((u,v)))]for u,v in zip(r0[::2],r0[1::2])))
        reps[c].append(S)
    return reps

if __name__=='__main__':
    reps=read(sys.argv[1])
    for c,P in enumerate(T):
        cs=blocks(P)
        A=orbits(cs)
        n,repc=coverage(reps[c],cs,A)
        assert n==RAW[c]
        print(c,len(A),n,repc,file=sys.stderr)
        print(c,len(A))
        for z,_ in A:print(z>>64,z&((1<<64)-1))
