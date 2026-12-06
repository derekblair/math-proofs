from itertools import product
def build(k):
    N=[set() for _ in range(2+10*k)]
    def e(a,b):assert a!=b and b not in N[a];N[a].add(b);N[b].add(a)
    e(0,1); last=[0,0]; D=[]
    for i in range(k):
        p,pp,q,qq,x,y,a,b,c,d=range(2+10*i,12+10*i)
        for a0,b0 in [(last[0],p),(last[1],q),
            (p,x),(q,x),(x,y),(y,pp),(y,qq),
            (p,a),(a,b),(b,pp),(q,c),(c,d),(d,qq),(a,c),(b,d)]:
            e(a0,b0)
        D.append(((p,a,b,pp),(p,x,y,pp),(q,c,d,qq),(q,x,y,qq)))
        last=[pp,qq]
    for z in last:e(z,1)
    assert all(len(a)==3 for a in N)
    return N,D
def path(D,i,choice):
    return (0,)+sum((t[2*i+j] for t,j in zip(D,choice)),())+(1,)
def rank2(v):
    d={}
    for w in v:
        while w:
            k=w.bit_length()
            if k in d:w^=d[k]
            else:d[k]=w;break
    return len(d)
p=0
for k in range(1,8):
    G,D=build(k)
    assert all(not(G[a]&G[b]) for a in range(len(G)) for b in G[a])
    S=list(product([0,1],repeat=k));A=[path(D,0,a) for a in S];B=[path(D,1,b) for b in S]
    assert all(len(s)==4*k+2 and len(set(s))==len(s) and all(y in G[x] for x,y in zip(s,s[1:])) for s in A+B)
    F=[]
    for a,x in zip(S,A):
        row=0
        v=set(x[1:-1]); e0={frozenset(e) for e in zip(x[1:-1],x[2:-1])}
        for i,(b,y) in enumerate(zip(S,B)):
            I=v&set(y[1:-1])
            E=e0&{frozenset(e) for e in zip(y[1:-1],y[2:-1])}
            true=sum(s*t for s,t in zip(a,b))
            assert len(I)==2*true and len(E)==true
            assert (len(I)-len(E))==true
            row|=int(not I)<<i;p+=1
        F.append(row)
    assert rank2(F)==2**k
print(f'PASS cubic degree, 4k+1 halves, exact overlap and full F2 rank, {p} pair controls at k=1..7')
