from profile import C, Q, ignore
from collections import defaultdict
from itertools import product
from functools import lru_cache

from chain import spectra

def ports(word):
    return minimal(spectra(word,odd=True,hazards=True))

def minimal(p):
    return tuple(sorted((m,b) for m,b in p if not any(m==u and a!=b and a&b==a for u,a in p)))

def mirror(s,H):
    return minimal(tuple((m,sum(1<<(s-2-i) for i in range(s-1) if b>>i&1)) for m,b in H))

def data():
    D={(1,22,((0,0),))}
    for i,(w,x) in enumerate(C,1):
        s=len(w)+1;d=int(36*(Q(17,18)*s-x))
        H=ports(w) if i not in ignore|{8,28} else ((0,0),(1,0)) if i in {8,28} else ((0,0),)
        assert (0,0) in H
        D.add((s,d,min(H,mirror(s,H))))
    R=[]
    for a in D:
        s,d,H=a
        def dom(b):
            ss,dd,G=b
            return ss==s and dd<=d and any(all(any(m==u and x&b==x for u,x in O)
                    for m,b in G) for O in (H,mirror(s,H)))
        others=[b for b in D if b!=a and dom(b)]
        if not others:R.append(a)
    return sorted(R)
    
def forbidden(k,e):
    ds=lambda a,b:min((a-b)%k,(b-a)%k)
    def pair(i,j):
        X=[i,i+1]; Y=[j,j+1]
        for a,b in product(X,Y):
            if ds(a,b)+2>=e and min(ds(x,y) for x,y in product(X,Y))+4>=e:return True
            if min(ds(a,y) for y in Y)+3>=e and min(ds(x,b) for x in X)+3>=e:return True
        return False
    return {i:sum(1<<j for j in range(k) if j!=i and pair(i,j)) for i in range(k)}

def run(k,e,D):
    T=64-k
    pairs=forbidden(k,e)
    assert all(pairs[i]>>j&1==pairs[j]>>i&1 for i in range(k) for j in range(k))
    assert all(min(j,k-j)>8 for j in range(k) if pairs[0]>>j&1)
    print('dangerous differences',k,e,[j for j in range(k) if pairs[0]>>j&1],flush=True)
    def words(n,b,A=()):
        if not n:yield A
        for i,(s,d,H) in enumerate(D):
            if n>=s and b>=d:
                yield from words(n-s,b-d,A+(i,))
    cnt=bad=orient=0
    for A in words(k,143-2*k):
        if A>min(A[i:]+A[:i] for i in range(len(A))):continue
        cnt+=1
        off=0
        options=[]
        for i in A:
            s,d,H=D[i]
            options.append(tuple(tuple((m,b<<off) for m,b in O) for O in sorted({H,mirror(s,H)})))
            off+=s
        assert off==k
        for O in product(*options):
            orient+=1
            cap=[0]*(len(O)+1)
            rest=[0]*(len(O)+1)
            for i in range(len(O)-1,-1,-1):
                cap[i]=cap[i+1]+max(m for m,b in O[i])
                b0=rest[i+1]
                for _,b in O[i]:b0|=b
                rest[i]=b0
            @lru_cache(None)
            def opt(i,t,ban):
                if not t:return True
                if cap[i]<t:return False
                for m,b in reversed(O[i]):
                    if m>t or b&ban:continue
                    x=b;c=ban
                    while x:
                        j=(x&-x).bit_length()-1
                        x&=x-1;c|=pairs[j]
                    if opt(i+1,t-m,c&rest[i+1]):return True
                return False
            if not opt(0,T,0):
                bad+=1
                break
    assert bad==0
    print('global hazard',k,e,cnt,orient,bad,flush=True)
    return cnt,orient

if __name__=='__main__':
    d=data()
    print('profiles',len(d),[(s,c,max(m for m,b in H)) for s,c,H in d],flush=True)
    assert [run(n,23,d) for n in range(41,45)]==[(8328,191095),(6730,86252),(5443,78540),(4308,91043)]
