def explicit(m,r):
    x=2*m;y=2*m+2*r
    p=list(range(y+1))
    p[1],p[x+1]=x+1,1
    p[x],p[y]=y,x
    X={1,2}|set(range(x,y))
    C=set(range(1,x+1))|{y-1,y}
    return p,{frozenset(T) for T in (X,C,{p[i] for i in X},{p[i] for i in C})}

def masks(n,i=0,S=0):
    if i>=n-1:
        yield S
    else:
        yield from masks(n,i+1,S)
        yield from masks(n,i+2,S|(3<<i))

def pair(p,S):
    n=len(p);E=[]
    for q,z in [(S,0),({p[x] for x in S},n)]:
        L=sorted(q)
        if any(b!=a+1 for a,b in zip(L[::2],L[1::2])):return None
        D=set(L[::2])
        E.extend((z+i,z+i+1) for i in range(n-1) if i not in D)
    E.extend((i,n+p[i]) for i in S)
    G=[[] for _ in range(2*n)]
    for u,v in E:G[u].append(v);G[v].append(u)
    T={0,n-1,n,2*n-1};O={0,n};I=T-O
    assert all(len(L)==(1 if i in T else 2) for i,L in enumerate(G))
    left=set(range(2*n));pairs=[]
    while left:
        Q=[left.pop()]
        for x in Q:
            for y in G[x]:
                if y in left:left.remove(y);Q.append(y)
        C=T.intersection(Q)
        if len(C)!=2 or not(C&O and C&I):return None
        pairs.append(C)
    return 0 if {0,n-1} in pairs else 2

def main():
    count=0
    cases=[(m,r) for m in range(2,7) for r in range(2,7) if m+r<=10]+[(6,6)]
    for m,r in cases:
        p,E=explicit(m,r);n=len(p)
        seen=set()
        for b in masks(n):
            if not b:continue
            S=frozenset(i for i in range(n) if b>>i&1)
            c=pair(p,S)
            if c is not None:
                assert c==2 and len(S) in (2*m+2,2*r+2)
                seen.add(S)
            count+=1
        assert seen==E
    for m in range(7,251):
        p,E=explicit(m,m)
        assert len(E)==4
        assert all(pair(p,S)==2 and len(S)==2*m+2 for S in E)
    print(f'{count} exact masks surveyed; all four usable masks at {len(cases)} unequal/equal cases, and balanced explicit covers through m=250')
if __name__=='__main__': main()
