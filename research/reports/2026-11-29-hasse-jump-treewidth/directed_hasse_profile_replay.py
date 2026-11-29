import random
from itertools import product

def hasse(n,A):
    reach=set(A)
    for k in range(n):
        reach.update((i,j) for i in range(n) for j in range(n)
                     if (i,k) in reach and (k,j) in reach)
    return frozenset((i,j) for i,j in reach
                     if not any((i,k) in reach and (k,j) in reach for k in range(n)))

def randomtree(L,rng):
    if len(L)==1:
        return L[0]
    rng.shuffle(L)
    i=rng.randrange(1,len(L))
    return randomtree(L[:i],rng),randomtree(L[i:],rng)

def leaves(t):
    if isinstance(t,int): return frozenset({t})
    return leaves(t[0])|leaves(t[1])

def profiles(V,U,A):
    und={}
    directed={}
    for v in V:
        h=tuple((v,u) in A or (u,v) in A for u in U)
        g=tuple(int((v,u) in A)+2*int((u,v) in A) for u in U)
        und[v]=h
        directed[v]=g
    return und,directed

def scan(t,U,A):
    V=leaves(t)
    und,d=profiles(V,sorted(U-V),A)
    f={}
    for v in V: f.setdefault(und[v],set()).add(d[v])
    assert all(len(s)<=2 for s in f.values())
    split=sum(len(s)==2 for s in f.values())
    k=len(f)
    if not isinstance(t,int):
        for c in t:
            a,b=scan(c,U,A)
            k=max(k,a); split+=b
    return k,split

def relname(T,P):
    if T[0]=='leaf': return 'leaf',T[1],P[T[2]]
    if T[0]=='union': return 'union',relname(T[1],P),relname(T[2],P)
    return T[0],P[T[1]],P[T[2]],relname(T[3],P)

def convert(t,U,A,k):
    V=leaves(t)
    if isinstance(t,int):
        return ('leaf',t,0),{t:0}
    TL,L=convert(t[0],U,A,k); TR,R=convert(t[1],U,A,k)
    # Syntactic palette permutations of the recursively built children.
    def permute(T,c,offset):
        live=sorted(set(c.values()))
        h=dict(zip(live,range(offset,offset+len(live))))
        h.update(zip(sorted(set(range(4*k))-set(h)),sorted(set(range(4*k))-set(h.values()))))
        return relname(T,h),{v:h[a] for v,a in c.items()}
    TL,L=permute(TL,L,0); TR,R=permute(TR,R,2*k)
    T=('union',TL,TR)
    for l in set(L.values()):
        for r in set(R.values()):
            pairs=[(x,y) for x in L for y in R if L[x]==l and R[y]==r]
            for op in [0,1]:
                p=[(x,y) if not op else (y,x) for x,y in pairs]
                yes={e in A for e in p}
                assert len(yes)==1
                if True in yes:
                    T=('join',l if not op else r,r if not op else l,T)
    C=L|R
    _,d=profiles(V,sorted(U-V),A)
    merge={}
    inv={}
    for v,p in d.items():
        if C[v] in inv: assert inv[C[v]]==p
        inv[C[v]]=p
        merge.setdefault(p,set()).add(C[v])
    renamed={}
    for group in merge.values():
        first=min(group)
        for g in group:
            renamed[g]=first
            if g!=first: T=('rename',g,first,T)
    return T,{v:renamed[a] for v,a in C.items()}

def evaluate(T,k):
    kind=T[0]
    if kind=='leaf':
        assert 0<=T[2]<4*k
        return {T[1]:T[2]},set()
    if kind=='union':
        L,AL=evaluate(T[1],k)
        R,AR=evaluate(T[2],k)
        assert not (set(L.values())&set(R.values()))
        return L|R,AL|AR
    l,r=T[1:3]
    assert 0<=l<4*k and 0<=r<4*k and l!=r
    C,A=evaluate(T[3],k)
    if kind=='rename':
        return {v:r if a==l else a for v,a in C.items()},A
    return C,A|{(u,v) for u in C for v in C if C[u]==l and C[v]==r}

def test(n,A,t):
    U=frozenset(range(n))
    k,s=scan(t,U,A)
    T,C=convert(t,U,A,k)
    D,E=evaluate(T,k)
    assert D==C and A==E
    return s

if __name__=='__main__':
    n=4
    A=frozenset({(0,2),(0,3),(2,1),(3,1)})
    assert test(n,A,((0,1),(2,3)))>=1
    rng=random.Random(166199)
    splits=0
    for n in range(2,17):
        for q in [0.12,0.28,0.52,0.82]:
            for _ in range(8):
                A=hasse(n,[(i,j) for i in range(n) for j in range(i+1,n) if rng.random()<q])
                splits+=test(n,A,randomtree(list(range(n)),rng))
    print('481 directed terms verified, including 480 randomized Hasse DAGs and',splits,'two-profile fibers in the random cases')
