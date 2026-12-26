from itertools import permutations,product
from functools import cache
import sys
E=tuple((u,v)for v in range(12)for u in range(v))
I={e:i for i,e in enumerate(E)}
def g(u):return u^1 if u<10 else u
F=sum(1<<I[(u,u+1)]for u in range(0,12,2))
def bits(z):
    while z:
        b=z&-z;z^=b
        yield b.bit_length()-1
def moved(z):
    return sum(1<<I[tuple(sorted((g(E[i][0]),g(E[i][1]))))]for i in bits(z))
@cache
def perfect(t):
    if not t:return (0,)
    x=(t&-t).bit_length()-1
    return tuple((1<<I[x,y])|k for y in range(x+1,12)if t>>y&1 for k in perfect(t^(1<<x)^(1<<y)))
def norm():
    for p in permutations(range(5)):
      for t in product(range(2),repeat=5):
       if sum(t)%2:continue # choose the even total flip representative of each coset
       for f in (0,1):
        yield [2*p[i]+(k^t[i])for i in range(5)for k in range(2)]+[10+f,11-f]
def run(path):
    allp=perfect(4095)
    assert len(allp)==10395
    assert sum(moved(x)==x for x in allp)==81
    A=sorted(m for m in allp if not m&F and m<moved(m)and not(m&moved(m)))
    assert len(A)==2480
    N=list(norm());assert len(N)==len({tuple(p)for p in N})==3840
    lookup={k:i for i,m in enumerate(A)for k in (m,moved(m))}
    print(len(A),len(N))
    for m in A:print(*bits(m))
    for p in N:print(*p)
    n=0
    for row in open(path):
        z=tuple(map(int,row.split()))
        assert len(z)==132
        matching=[]
        for i in range(0,132,12):
            L=z[i:i+12];assert sorted(L)==list(range(12))
            matching.append(sum(1<<I[tuple(sorted((L[v],L[v+1])))]for v in range(0,12,2)))
        assert len(set(matching))==11 and F in matching
        ids={lookup[m]for m in matching if m!=F}
        assert len(ids)==5 and {k for i in ids for k in (A[i],moved(A[i]))}==set(matching)-{F}
        assert len(set(e for m in matching for e in bits(m)))==66
        print(*sorted(ids));n+=1
    print('converted',n,file=sys.stderr)
if __name__=='__main__':run(sys.argv[1])
