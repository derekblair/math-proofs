from itertools import product, permutations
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
        yield tuple(u^k for u in range(12))
def normalizer():
    for a,b in permutations((1,2,3),2):
       A=(0,a,b,a^b)
       for ps in permutations(range(3)):
         for x,y in product(range(4),repeat=2):
            yield [4*ps[i]+(A[w]^(0,x,y)[i])for i in range(3)for w in range(4)]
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
    assert len(set(N))==576 and len(A)==399
    print(len(A),len(N))
    for z,_ in A:print(z>>64,z&((1<<64)-1))
    for p in N:print(*p)
    z=0
    for row in open(path):
        c,*L=map(int,row.split())
        assert c==0 and len(L)==132
        F=[]
        for i in range(0,132,12):
            X=L[i:i+12]
            assert sorted(X)==list(range(12))
            F.append(sum(1<<I[tuple(sorted((X[j],X[j+1])))]for j in range(0,12,2)))
        assert len(set(F))==11 and len({e for m in F for e in bits(m)})==66
        ids={inv[m]for m in F}
        assert {m for i in ids for m in A[i][1]}==set(F)
        print(len(ids),*sorted(ids))
        z+=1
    print('converted',z,file=sys.stderr)
if __name__=='__main__':run(sys.argv[1])
