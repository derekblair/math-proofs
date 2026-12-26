from itertools import combinations,permutations,product
import sys
V=tuple(range(12));E=tuple(combinations(V,2));idx={e:i for i,e in enumerate(E)}
def g(u):return u^1 if u<10 else u
def fM(M):return tuple(sorted(tuple(sorted((g(u),g(v))))for u,v in M))
def matchings(L):
    if not L:
        yield ()
        return
    a,*R=L
    for i,b in enumerate(R):
        if g(a)==b or a>=10 and b>=10:continue
        for M in matchings(R[:i]+R[i+1:]):yield ((a,b),)+M
def orbitlist():
    A=[]
    for M in matchings(V):
        T=fM(M)
        if M<T and not(set(M)&set(T)):A.append(M)
    assert len(A)==len(set(A))==2480
    return A
def normalizer():
    for ps in permutations(range(5)):
      for shifts in product(range(2),repeat=4):
        sh=(0,)+shifts
        for f in (0,1):
          yield [2*ps[i]+((u%2)^sh[i])for i in range(5)for u in range(2)]+[10+f,11-f]
def emit():
    A=orbitlist();N=list(normalizer())
    assert len(N)==len({tuple(p)for p in N})==3840
    print(len(A),len(N))
    for M in A:print(*(idx[e]for e in M))
    for p in N:print(*p)
def decode(path):
    A=orbitlist()
    fix=tuple((i,i+1)for i in range(0,12,2))
    for r in open(path):
        S=tuple(map(int,r.split()));assert len(S)==5
        F=tuple(sorted((fix,)+tuple(T for i in S for T in (A[i],fM(A[i])))))
        assert sorted(e for M in F for e in M)==list(E)
        print(*(u for M in F for e in M for u in e))
if __name__=='__main__':
    if len(sys.argv)==1:emit()
    else:decode(sys.argv[1])
