from noisy import count,dot
from itertools import combinations
from collections import Counter
from random import Random
S=Counter();rng=Random(1411)
def brute(A):return sum((q:=len(s&t))*(q-1)//2 for s,t in combinations(A,2))
def witness(L,m,r):
    V={(0,i) for i in range(len(L))}|{(1,j) for j in range(m)}
    def inside(T,Q):
        out=0
        for k in range(len(T)+1):
            for I in combinations(sorted(T),k):
                E=Q|set(I);S={j for t,j in E if t==1}
                keep=[i for i in range(len(L)) if (0,i) not in E]
                out+=(-1)**k*count([L[i]-S for i in keep],m,[r[i] for i in keep],Counter())[0]
        return out
    T=set()
    while len(T)<4:
        U=sorted(V-T);z=inside(T,set());assert z>0
        while len(U)>1:
            k=len(U)//2
            if inside(T,set(U[:k]))<z:U=U[:k]
            else:U=U[k:]
        T.add(U[0])
    A={i for t,i in T if not t};B={i for t,i in T if t}
    assert len(A)==len(B)==2 and all(B<=L[i] for i in A)
for _ in range(550):
    d=rng.randrange(0,5);n=rng.randrange(0,18);m=rng.randrange(0,18)
    U=[rng.randrange(1<<d) for i in range(n)];V=[rng.randrange(1<<d) for j in range(m)]
    r=[rng.randrange(5) for i in range(n)]
    L=[{j for j,v in enumerate(V) if dot(u,v)}^set(rng.sample(range(m),rng.randrange(min(m,k)+1))) for u,k in zip(U,r)]
    a,t,E=count(L,m,r,S,True)
    assert a==brute(L) and t<=1<<d
    S['arbitrary noisy inputs']+=1
    if a and S['literal witnesses']<30:witness(L,m,r);S['literal witnesses']+=1
    if any(len(q)>r[i] for i,q in enumerate(E)):S['changed basis approximation']+=1
for d in range(2,7):
    N=1<<d;R=1<<(d//2)
    B=[{j for j in range(N) if dot(i,j)} for i in range(N)]
    A=[B[i]^set(range(i,min(N,i+R))) for i in range(N)]
    K=[sum(1<<j for j in u) for u in A];D={}
    for x in K:
        while x:
            j=x.bit_length()-1
            if j not in D:D[j]=x;break
            x^=D[j]
    assert len(D)>=N-d
    a,t,E=count(A,N,[R]*N,S,True)
    assert a==brute(A) and t<=N
    S['high-rank band-corrupted parity inputs']+=1
assert S['changed basis approximation']>0
print('PASS',dict(sorted(S.items())))
