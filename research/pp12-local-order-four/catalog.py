from base import *
from itertools import permutations, product
from collections import defaultdict

TYPES=((4,4,4),(4,4,2,2),(4,4,2,1,1),(4,4,1,1,1,1))
def maps(parts):
    base=[sum(parts[:i]) for i in range(len(parts))]
    buckets=defaultdict(list)
    for i,k in enumerate(parts):buckets[k].append(i)
    for bl in product(*(tuple(permutations(v))for v in buckets.values())):
      block = {i:j for u,w in zip(buckets.values(),bl)for i,j in zip(u,w)}
      for t in product(*(range(a)for a in parts[1:])):
        shifts=(0,)+t
        for m in (1,3):
          yield tuple(base[block[i]]+(m*j+shifts[i])%k
                      for i,k in enumerate(parts) for j in range(k))

def data(parts):
    p=action(parts)
    n,A=admissible(p)
    mp={M:i for i,(_,O)in enumerate(A)for M in O}
    act=list(maps(parts))
    assert len(act)==len(set(act))
    B=[]
    for g in act:
      L=tuple(mp[transform(O[0],g)]for _,O in A)
      assert len(set(L))==len(L)
      B.append(L)
    return n,A,B

def emit(path):
    with open(path,'w')as out:
      for j,part in enumerate(TYPES):
        n,A,B=data(part)
        print(j,n,len(A),len(B),file=out)
        for m,O in A:print(m,file=out)
        for L in B:print(*L,file=out)
        print(part,n,len(A),len(B),file=sys.stderr)

def decode(path):
    catalogs=[data(T)[1]for T in TYPES]
    for line in open(path):
        typ,*ids=map(int,line.split())
        A=catalogs[typ]
        C=tuple(sorted(M for i in ids for M in A[i][1]))
        assert sorted(e for M in C for e in M)==list(E)
        print(typ,*(x for M in C for e in M for x in e))
if __name__=='__main__':
    if sys.argv[1]=='emit':emit(sys.argv[2])
    elif sys.argv[1]=='decode':decode(sys.argv[2])
