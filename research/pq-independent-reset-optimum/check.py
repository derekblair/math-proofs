from fractions import Fraction
from functools import lru_cache
from itertools import product

def bits(m): return m.bit_count()

def capture_masks(n,f):
    return tuple(x for x in range(1<<n) if bits(x)<=f)

@lru_cache(None)
def step(n, reachable, reset, f):
    return frozenset((s & ~reset) | c for s in reachable for c in capture_masks(n,f))

def suffix_caps(n, resets, fs):
    all_=(1<<n)-1
    e=len(fs)
    Y=0
    F=0
    rules=[(0,0)]
    for h in range(1,e+1):
        Y|=resets[e-h]
        F+=fs[e-h]
        if h==e:
            Y=all_   # Every worker started clean before the first captures.
        rules.append((Y,F))
    return rules

def formula_min(n,q,fs):
    if any(f>q for f in fs):
        return None
    prefix=0
    while prefix < len(fs) and sum(fs[:prefix+1])<=q:
        prefix+=1
    u=fs[prefix:]
    if not u: return 0
    nblocks=1
    curr=0
    for f in u:
        if curr+f>q:
            nblocks+=1
            curr=0
        curr+=f
    return sum(u)+(n-q)*nblocks

@lru_cache(None)
def extend(n,q,costs,f):
    out={}
    for reach,v in costs:
        for reset in range(1<<n):
            ns=step(n,reach,reset,f)
            if any(bits(x)>q for x in ns): continue
            c=v+bits(reset)
            if ns not in out or c<out[ns]: out[ns]=c
    return frozenset(out.items())

@lru_cache(None)
def brute_dp(n,q,fs):
    if not fs: return frozenset({(frozenset({0}),0)})
    return extend(n,q,brute_dp(n,q,fs[:-1]),fs[-1])

def test_matroid():
    ct=0
    for n,e in ((2,4),(3,3),(4,2)):
        for fs in product(range(min(n,2)+1),repeat=e):
            for rs in product(range(1<<n),repeat=e):
                r=frozenset({0})
                for i in range(e):
                    r=step(n,r,rs[i],fs[i])
                bounds=suffix_caps(n,rs,fs)
                assert r=={x for x in range(1<<n) if all(bits(x&Y)<=F for Y,F in bounds)}
                assert max(map(bits,r))==min(n-bits(Y)+F for Y,F in bounds)
                ct+=1
    return ct

def test_minimum():
    ct=0
    for n,e0 in ((2,5),(3,5),(4,4)):
        for q in range(n):
            for e in range(e0+1):
                for fs in product(range(min(3,n)+1), repeat=e):
                    attained=brute_dp(n,q,fs)
                    actual=min((v for _,v in attained),default=None)
                    target=formula_min(n,q,fs)
                    assert actual==target,(n,q,fs,actual,target)
                    if fs and len(set(fs))==1 and 0<fs[0]<=q:
                        f=fs[0]
                        H=q//f
                        U=max(0,e-H)
                        assert target==f*U+(n-q)*((U+H-1)//H)
                    ct+=1
    return ct

def test_periodic():
    ct=0
    for n in range(2,26):
        for q in range(1,n):
            for f in range(1,q+1):
                H=q//f
                L=n-q+f*H
                rates=[L//H+int(j<L%H) for j in range(H)]
                rs=[]
                cursor=0
                for e in range(4*max(n,H)):
                    k=rates[e%H]
                    rs.append(sum(1<<((cursor+j)%n) for j in range(k)))
                    cursor=(cursor+k)%n
                    if e+1>=H:
                        Y=0
                        for row in rs[-H:]: Y|=row
                        assert bits(Y)==L
                        assert n-bits(Y)+f*H==q
                    else:
                        assert (e+1)*f<=q
                assert max(rates)==(L+H-1)//H
                ct+=1
    assert 61*(1184+1088)+9*64*(32+16)==166240
    assert 9*64*(1184+1088+32+16)==1336320
    assert Fraction(61,9)==Fraction(4)+Fraction(64-39,9)
    return ct

if __name__=="__main__":
    print("exact reachable-set/suffix fixtures:",test_matroid())
    print("finite-horizon optimality against independent state search:",test_minimum())
    print("phased cyclic schedule fixtures:",test_periodic())
    print("PASS fixed- and variable-budget ideal scheduling checks")
