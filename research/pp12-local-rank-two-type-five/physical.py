from itertools import product
from functools import cache
import sys
E=tuple((u,v)for v in range(12)for u in range(v))
I={e:i for i,e in enumerate(E)}
def bits(z):
    while z:
       b=z&-z;z^=b
       yield b.bit_length()-1
@cache
def perfect(v):
    if not v:return (0,)
    x=(v&-v).bit_length()-1
    return tuple((1<<I[x,y])|m for y in range(x+1,12)if v>>y&1
                 for m in perfect(v^(1<<x)^(1<<y)))
def lookup(p):return [1<<I[tuple(sorted(p[u]for u in e))]for e in E]
def image(z,L):return sum(L[k]for k in bits(z))
def translations():
    for k in range(4):
        yield tuple(u^(k if u<4 else k>>1 if u<8 else k&1)for u in range(12))
def normalizer():
    for swap in (0,1):
       for a,b in product(range(2),repeat=2):
          for off in product(range(2),repeat=4):
            p=[x if not swap else ((x>>1)|((x&1)<<1))for x in range(4)]
            for grp,j,t in product(range(2),repeat=3):
                p.append(4+4*(grp^swap)+2*(j^(a,b)[grp])+(t^off[2*grp+j]))
            yield p
def packs():
    T=list(map(lookup,translations()))
    F=perfect((1<<12)-1);assert len(F)==10395
    A=[]
    for m in F:
       O=tuple(sorted({image(m,t)for t in T}))
       if m!=O[0]:continue
       z=0
       for e in O:
          if e&z:break
          z|=e
       else:A.append((z,O))
    return A
def run(path):
    A=packs()
    inv={F:i for i,(_,O)in enumerate(A)for F in O}
    N=[]
    for g in normalizer():
        t=lookup(g)
        N.append(tuple(inv[image(O[0],t)]for _,O in A))
    assert len(set(N))==128 and len(A)==315
    keys=set()
    tally=0
    for row in open(path):
        c,*L=map(int,row.split())
        assert c==5 and len(L)==132
        F=[]
        for i in range(0,132,12):
            X=L[i:i+12]
            assert sorted(X)==list(range(12))
            F.append(sum(1<<I[tuple(sorted((X[j],X[j+1])))]for j in range(0,12,2)))
        assert len(set(F))==11 and len({e for m in F for e in bits(m)})==66
        ids={inv[m]for m in F}
        assert {m for i in ids for m in A[i][1]}==set(F)
        O={tuple(sorted(h[i]for i in ids))for h in N}
        assert len(O)==128 and min(O) not in keys
        keys.add(min(O));tally+=len(O)
    assert len(keys)==216 and tally==27648
    print(len(keys),tally,file=sys.stderr)
    print(len(A),len(N))
    for z,_ in A:print(z>>64,z&((1<<64)-1))
    for p in N:print(*p)
if __name__=='__main__':run(sys.argv[1])
