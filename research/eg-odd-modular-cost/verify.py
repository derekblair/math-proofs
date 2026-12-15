from itertools import combinations
def kernels(n):
    D=[3]*n
    E=[]
    def row(i,j):
        if i==n:
            if not any(D):yield tuple(E)
            return
        if j==n:
            if D[i]==0:yield from row(i+1,i+2)
            return
        for a in range(min(D[i],D[j])+1):
            D[i]-=a;D[j]-=a;E.extend([(i,j)]*a)
            yield from row(i,j+1)
            D[i]+=a;D[j]+=a
            if a:del E[-a:]
    return row(0,1)
def comp(n,E,banned=()):
    G=[[]for _ in range(n)]
    for j,(u,v) in enumerate(E):
        if j not in banned:G[u].append(v);G[v].append(u)
    C={}
    for u in range(n):
        if u not in C:
            T=[u];C[u]=u
            for x in T:
                for y in G[x]:
                    if y not in C:C[y]=u;T.append(y)
    return tuple(C[i] for i in range(n))
def groups(S):
    D={}
    for i,s in enumerate(S):D.setdefault(s,set()).add(i)
    return {frozenset(x)for x in D.values()}
def inspect(n,E):
    if len(set(comp(n,E)))!=1 or any(len(set(comp(n,E,(j,))))!=1 for j in range(len(E))):return
    # Independent full binary-even-support incidence computation.
    bits=[0]*len(E);k=0
    for mask in range(1<<len(E)):
        D=0
        for i,(u,v) in enumerate(E):
            if mask>>i&1:D^=(1<<u)^(1<<v)
        if D:continue
        for i in range(len(E)):
            if mask>>i&1:bits[i]|=1<<k
        k+=1
    assert k==1<<(len(E)-n+1) and all(bits)
    S=groups(bits)
    cuts={j:[]for j in range(n)}
    for i,j in combinations(range(len(E)),2):
        D=comp(n,E,(i,j));t=len(set(D))>1
        assert t==(bits[i]==bits[j])
        if t:
            for v in range(n):cuts[v].append(D[v])
    P=groups([tuple(cuts[i]) for i in range(n)])
    assert all(len(V)>=2 for V in P)
    C={v:i for i,V in enumerate(P) for v in V}
    T={i for i,(u,v) in enumerate(E) if C[u]!=C[v]}
    assert all((len(s)>1)==s.issubset(T) for s in S)
    assert len(T)==len(P)+sum(len(s)>1 for s in S)-1
    cycleMasks=[]
    lists=[[]for _ in range(2*a)]
    for i,(x,y) in enumerate(E):
        lists[x].append((y,i));lists[y].append((x,i))
    def cycles(origin,v,visited,bits):
        for w,i in lists[v]:
            if bits>>i&1:continue
            if w==origin and bits:
                cycleMasks.append(bits|(1<<i))
            elif w>origin and not(visited>>w&1):
                cycles(origin,w,visited|(1<<w),bits|(1<<i))
    for v in range(2*a):cycles(v,v,1<<v,0)
    assert cycleMasks
    for d in (3,5,7,9,11):
        weights=[d if x//2==y//2 else (1 if x%2==0 else d-1) for x,y in E]
        assert all(sum(w for i,w in enumerate(weights) if bits>>i&1)%d==0 for bits in cycleMasks)
        q=sum(weights)-len(E)
        assert q==(a+2)*(d-1)+(a-1)*(d-2)
        assert 2*q==(2*d-3)*2*a+2*d
print('Five optimal chain sizes and five odd moduli; every literal kernel cycle checked: PASS')
