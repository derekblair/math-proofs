from collections import Counter

def deletion(mask):
    s = sorted(mask)
    if len(s)%2 or any(a+1 != b for a,b in zip(s[::2],s[1::2])):
        return None
    return set(s[::2])

def classify(p,S):
    k=len(p)
    D=deletion(S); E=deletion(p[i] for i in S)
    if D is None or E is None:
        return None
    H=[(i,i+1) for i in range(k-1) if i not in D]
    H+=[(k+i,k+i+1) for i in range(k-1) if i not in E]
    H+=[(i,k+p[i]) for i in S]
    O={0,k}; T=O|{k-1,2*k-1}
    G=[[] for _ in range(2*k)]
    for u,v in H: G[u].append(v); G[v].append(u)
    assert all(len(G[x])==(1 if x in T else 2) for x in range(2*k))
    unseen=set(range(2*k))
    pairs=[]
    while unseen:
        Q=[unseen.pop()]
        for x in Q:
            for y in G[x]:
                if y in unseen:
                    Q.append(y); unseen.remove(y)
        U=frozenset(T.intersection(Q))
        if len(U)!=2: return None
        pairs.append(U)
    kind=0 if frozenset((0,k-1)) in pairs else 1 if frozenset(O) in pairs else 2
    H={tuple(sorted(e)) for e in H}
    fixed=H=={tuple(sorted((2*k-1-u,2*k-1-v))) for u,v in H}
    return kind,fixed

def main():
    p=(4,1,2,7,0,5,6,3)
    count=Counter()
    fixed=Counter()
    for bits in range(256):
        S={i for i in range(8) if bits>>i&1}
        z=classify(p,S)
        if z is not None:
            kind,sym=z
            count[kind]+=1
            if sym:fixed[kind]+=1
    assert [count[i] for i in range(3)]==[1,7,4]
    assert [fixed[i] for i in range(3)]==[1,3,0]
    tested=0
    for k in range(2,18):
        p=(k-1,*range(1,k-1),0)
        good=set()
        for bits in range(1,1<<k):
            S=frozenset(i for i in range(k) if bits>>i&1)
            z=classify(p,S)
            if z is not None and z[0]!=1: good.add(S)
            tested+=1
        expected = ({frozenset(range(k-1)),frozenset(range(1,k))} if k%2 else
                    {frozenset(range(2))} if k==2 else set())
        assert good==expected
    print(f'k=8 full counts (1,7,4); swap-fixed counts (1,3,0); {tested} masks for the endpoint-swap family')

if __name__=='__main__': main()
