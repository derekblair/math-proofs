"""Check raw counts on the 66 physical edges and cover them by disjoint rep orbits."""
from itertools import permutations, product
from shapes import direct_shapes, GL, move
from functools import lru_cache
import sys
V=tuple(range(12))
E=tuple((u,v)for v in V for u in range(v))
ei={e:i for i,e in enumerate(E)}
RAW=[34560,0,0,0,0,9216,9792,6912,0,0]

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

def model(Ks):
    xx=tuple(tuple(x for x in range(8)if z>>x&1)for z in Ks)
    C=[]
    for K in xx:
        C.append(sorted({tuple(sorted(g^k for k in K))for g in range(8)}))
    labeled=tuple((i,c)for i,U in enumerate(C)for c in U)
    maps=[]
    for g in range(8):
        maps.append(tuple(labeled.index((i,tuple(sorted(x^g for x in c))))for i,c in labeled))
    return C,labeled,maps

def transpose(p):
    return [1<<ei[tuple(sorted((p[u],p[v])))]for u,v in E]

def trans(z,tab):
    return sum(tab[i]for i in bits(z))

def orbits(maps):
    tables=[transpose(p)for p in maps]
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

def normalizer(Ks,C,labeled):
    for a in GL:
        target=tuple(move(K,a)for K in Ks)
        if sorted(target)!=list(Ks):continue
        for pi in permutations(range(len(Ks))):
            if any(Ks[pi[i]]!=target[i]for i in range(len(Ks))):continue
            for hs in product(*(tuple(c[0]for c in C[pi[i]])for i in range(len(Ks)))):
                yield tuple(labeled.index((pi[i],tuple(sorted(a[x]^hs[i] for x in c))))for i,c in labeled)

def coverage(reps,Ks,C,labeled,packs):
    inv={m:i for i,(_,O)in enumerate(packs)for m in O}
    moves=set()
    # Empty factorization classes have no submitted representatives. Their raw
    # count is checked independently by the physical exact-cover program.
    if not reps:return 0,0
    for p in normalizer(Ks,C,labeled):
        t=transpose(p)
        q=tuple(inv[trans(O[0],t)]for _,O in packs)
        assert len(set(q))==len(packs)
        moves.add(q)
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
    reps=[[]for _ in range(10)]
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
    for c,Ks in enumerate(direct_shapes()):
        C,labeled,maps=model(Ks)
        A=orbits(maps)
        n,repc=coverage(reps[c],Ks,C,labeled,A)
        assert n==RAW[c]
        print(c,len(A),n,repc,file=sys.stderr)
        print(c,len(A))
        for z,_ in A:print(z>>64,z&((1<<64)-1))
