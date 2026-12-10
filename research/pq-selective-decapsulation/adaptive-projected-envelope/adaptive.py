"""Exact synthetic controls. No implementation of public-key cryptography."""
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from math import comb

def field_open_path(p,t):
    offset=(0,2,0,5,3)
    def row(i):
        return (p[0]+i*p[1]+i*i*p[2]+offset[i]) % 7
    i=t%5
    a=row(i)
    j=(i+1+a%4)%5
    b=row(j)
    return t,i,a,j,b

def adaptive_open():
    v=list(product(range(7),repeat=3))
    real=Counter(field_open_path(p,p[2]) for p in v)
    fake=Counter(field_open_path(p,t) for p in v for t in range(7))
    assert Counter({key:n*7 for key,n in real.items()}) == fake
    print("post-test adaptive GF7 row openings: 343 real paths, 2401 independent-test paths, exact scaled measures agree")

def coverage():
    # Any complete path can depend on the test and on responses to earlier adaptive queries.
    n,a,g=6,2,3
    sets=list(map(frozenset,combinations(range(n),g)))
    uncovered=[0,0]; kept=[0,0]
    for s in product((0,1),repeat=n):
        for u in (0,1):
            for b in (0,1):
                t=(s[0]^s[1]) if b==0 else u
                i=t
                j=1-i if s[i]==0 else 2
                final=int(((s[i] ^ s[j])==t))
                F={i,j}
                uncovered[b]+=final
                for G in sets:
                    if F<=G:
                        kept[b]+=final
    assert uncovered[0]!=uncovered[1]
    assert Fraction(kept[0]-kept[1],len(sets)*(uncovered[0]-uncovered[1])) == Fraction(comb(g,a),comb(n,a))
    print("nonzero adaptive-full toy branch gap multiplied exactly by", Fraction(comb(g,a),comb(n,a)))

def tight_auxiliary_mask():
    n,a,g=6,2,3
    subsets=list(map(frozenset,combinations(range(n),a)))
    fixed=frozenset(range(g))
    def run(adaptive, real):
        cnt=Counter()
        for T in subsets:
            F=T if adaptive else fixed
            for S in product((0,1),repeat=n):
                for K,t0 in product((0,1),repeat=2):
                    t=K if real else t0
                    m=(K+sum(S[i] for i in T))%2
                    cnt[T, m, tuple(S[i] for i in sorted(F)), t]+=1
        return cnt
    def tv(a,b):
        return Fraction(sum(abs(a[k]-b[k]) for k in a.keys()|b.keys()),2*sum(a.values()))
    static=tv(run(False,True),run(False,False))
    adapt=tv(run(True,True),run(True,False))
    assert (static,adapt)==(Fraction(1,10),Fraction(1,2))
    print("tight synthetic static/adaptive total variation:",static,adapt)

def numbers():
    assert comb(64,4)==635376 and comb(21,4)==5985
    for q in (29,36,42,46):
        f=q-25
        h=32*(88-q)
        b=7837+2496*q+h
        i=72957+1088*q+h
        print("q/f/helper/whole-batched/whole-independent/guess-loss:",q,f,h,b,i,Fraction(comb(64,4),comb(f,4)))
    assert 7837+2496*46+1344==123997 and 72957+1088*46+1344==124349
    assert (82109+4*2496+128,106397+4*1088+128) == (92221,110877)
    print("four extra fresh opening calls, with raw replies: 92221 vs 110877")

if __name__=="__main__":
    adaptive_open()
    coverage()
    tight_auxiliary_mask()
    numbers()
