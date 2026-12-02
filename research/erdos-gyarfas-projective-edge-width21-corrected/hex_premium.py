from chain import graph,chain_faces,offsets
from profile import C,Q,ignore,refine
from itertools import product
from functools import lru_cache

def route(word):
    F=chain_faces(word)
    G,_=graph(word,F)
    n=len(word)+1
    d=offsets(G,n)
    H={tuple(sorted(f[3:5])):1<<j for j,f in enumerate(F) if word[j]==6}
    def ext(v,A,k,U):
        if v==n-1:
            yield k+1-n,U
        else:
            for w in G[v]-A:
                if d[w]>2:continue
                bad=0
                if d[v]==d[w]==2:
                    bad=H[tuple(sorted((v,w)))]
                yield from ext(w,A|{w},k+1,U|bad)
    return tuple(set(ext(0,{0},0,0)))

def premium(i):
    from rots66 import FACES
    from collections import defaultdict,deque
    F=FACES+([(6,10,11)] if i==30 else [])
    G=defaultdict(set)
    for f in F:
        for a,b in zip(f,f[1:]+f[:1]):G[a].add(b);G[b].add(a)
    d=offsets(G,6)
    L=set()
    for u in G:
        if d[u]!=2:continue
        feet_u={b for b in range(6) if G[u]&G[b]}
        for v in G[u]:
            if v>u and d[v]==2:
                feet_v={b for b in range(6) if G[v]&G[b]}
                assert max(len(feet_u),len(feet_v))>=3
    def ext(v,A,k):
        if v==5:
            yield k-5,0
        else:
            for w in G[v]-A:
                if d[w]<=2:yield from ext(w,A|{w},k+1)
    return tuple(set(ext(0,{0},0)))

def minimal(p):
    return tuple(sorted((m,b) for m,b in set(p)
                        if not any(m==u and a!=b and a&b==a for u,a in p)))

def mirror(s,H):
    return minimal(tuple((m,sum(1<<(s-2-i) for i in range(s-1) if b>>i&1)) for m,b in H))

def data():
    D={(1,22,((0,0),))}
    for i,(w,x) in enumerate(C,1):
        s=len(w)+1;d=int(36*(Q(17,18)*s-x))
        H=route(refine.get(i,w)) if i not in ignore else ((0,0),)
        if i in (29,30):H=premium(i)
        if i==8:
            # Left or right trimmed 3+6: tag both possible hex locations.
            H=tuple((m,5 if b else 0) for m,b in H)
        assert (0,0) in H
        H=minimal(H)
        D.add((s,d,min(H,mirror(s,H))))
    R=[]
    def order(a,b):
        s,d,H=a; ss,dd,G=b
        return ss==s and dd<=d and any(all(any(m==u and x&z==x for u,x in O)
                    for m,z in G) for O in (H,mirror(s,H)))
    for a in D:
        if not any(b!=a and order(a,b) and (not order(b,a) or b<a) for b in D):R.append(a)
    return sorted(R)

def forbidden(k,e):
    m=k//2
    assert e==m+4
    dist=lambda a,b:min((a-b)%k,(b-a)%k)
    def condition(i,j):
        return (dist(i,j)==m and dist(i+1,j+1)==m) or (dist(i,j+1)==m and dist(i+1,j)==m)
    return {i:sum(1<<j for j in range(k) if j!=i and condition(i,j)) for i in range(k)}

def run(k,e,D):
    T=64-k
    P=forbidden(k,e)
    print('hex paired offsets',k,e,[j for j in range(k) if P[0]>>j&1],flush=True)
    def words(n,b,A=()):
        if not n:yield A
        for i,(s,d,H) in enumerate(D):
            if n>=s and b>=d:
                yield from words(n-s,b-d,A+(i,))
    @lru_cache(None)
    def bad(h):
        s=0
        while h:
            j=(h&-h).bit_length()-1;h&=h-1
            s|=P[j]
        return s
    words_n=bad_n=ori_n=hard=0
    pure=[{m for m,b in H if b==0} for _,_,H in D]
    for A in words(k,143-2*k):
        if A>min(A[i:]+A[:i] for i in range(len(A))):continue
        words_n+=1
        Z=1
        for i in A:
            V=Z;Z=0
            for m in pure[i]:Z|=V<<m
        if (Z>>T)&1:continue
        hard+=1
        start=0;options=[]
        for i in A:
            s,d,H=D[i]
            options.append(tuple(tuple((m,b<<start) for m,b in O) for O in sorted({H,mirror(s,H)})))
            start+=s
        for O in product(*options):
            ori_n+=1
            Cap=[0]*(len(O)+1);rest=[0]*(len(O)+1)
            for i in range(len(O)-1,-1,-1):
                Cap[i]=Cap[i+1]+max(m for m,b in O[i])
                rest[i]=rest[i+1]
                for _,b in O[i]:rest[i]|=b
            @lru_cache(None)
            def solve(i,t,ban):
                if not t:return True
                if Cap[i]<t:return False
                for m,b in reversed(O[i]):
                    if m<=t and not b&ban and solve(i+1,t-m,(ban|bad(b))&rest[i+1]):return True
                return False
            if not solve(0,T,0):
                bad_n+=1
                if bad_n<=3:print('bad',A,flush=True)
                break
    assert bad_n==0
    assert bad_n==0
    print('HEX',k,e,words_n,hard,ori_n,bad_n,flush=True)
    return words_n,hard,ori_n
    return words_n,hard,ori_n

if __name__=='__main__':
    D=data()
    assert [run(k,21,D) for k in [34,35]]==[(145325,4321,16286),(133186,220,1360)]
