from collections import Counter

def field(t,poly):
    q=1<<t
    def mul(x,y):
        o=0
        while y:
            if y&1:o^=x
            y>>=1;x<<=1
            if x&q:x^=poly
        return o
    def pow(a,k):
        r=1
        for _ in range(k):r=mul(r,a)
        return r
    assert len({pow(2,i) for i in range(q-1)})==q-1 and pow(2,q-1)==1
    return mul,pow

def cert(t,poly):
    mul,pow=field(t,poly);n=(1<<t)-1
    V=set(range(1,n+1));full={}
    for a in V:
        for b in V:
            if a<b:full.setdefault(a^b,set()).add((a,b))
    assert set(full)==V and all(len(C)==(n-1)//2 and len({x for e in C for x in e})==n-1 for C in full.values())
    runs=[]
    for j in (1,2,4):
        v=[pow(2,j*k) for k in range(n)]
        assert set(v)==V and len(v)==len(set(v))
        E={a^b:tuple(sorted((a,b))) for a,b in zip(v,v[1:]+v[:1])}
        assert set(E)==V and all(e in full[c] for c,e in E.items())
        assert Counter(x for e in E.values() for x in e)=={x:2 for x in V}
        runs.append(E)
    r=(n+1)//2
    A={c:({E[c] for E in runs} if c<=r else C.copy()) for c,C in full.items()}
    assert all(len(A[c])==3 for c in range(1,r+1))
    assert all(E[c] in A[c] for E in runs for c in V)
    assert all({E[c] for E in runs}==A[c] for c in range(1,r+1))
    assert sum(map(len,A.values()))==3*r+((n-1)//2)**2
    print('actual mixed instance',n,'colors,',sum(map(len,A.values())),
          'allowed edges,',r,'three-choice colors, three spanning witnesses')

for t,p in [(3,0b1011),(4,0b10011),(5,0b100101)]:cert(t,p)
