from profile import C, Q, ignore, profiles, refine
from itertools import product

def subprofiles(chain):
    l=len(chain)+1
    return tuple(tuple(sum(1<<m for m in profiles(chain[i:j])) if i<j else 1
                       for j in range(l)) for i in range(l))

def flip(M):
    s=len(M)
    return tuple(tuple(M[s-1-j][s-1-i] if i<=j else 1 for j in range(s)) for i in range(s))

def BitSum(a,b,targ):
    o=0
    for j in range(targ+1):
        if b>>j&1:o|=a<<j
    return o&((1<<(targ+1))-1)

def row(i):
    word,c=C[i-1]
    s=len(word)+1
    d=int(36*(Q(17,18)*s-c))
    M=[[1]*s for _ in range(s)]
    if i in refine:
        M[0][s-1]=sum(1<<z for z in profiles(refine[i]))
        M=tuple(map(tuple,M))
    elif i not in ignore:
        M=subprofiles(word)
        assert M[0][-1]==sum(1<<z for z in profiles(word))
    else:M=tuple(map(tuple,M))
    return s,d,M[0][-1].bit_length()-1,min(M,flip(M))

def build():
    D={(1,22,0,((1,),))}|{row(i) for i in range(1,37)}
    # remove if another profile with same size overapproximates adversary:
    # smaller/equal deficit and guarantees only a subset of increments
    D={a for a in D if not any(b[0]==a[0] and b[1]<=a[1] and a!=b and
       all(bv&av==bv for ar,br in zip(a[3],b[3]) for av,bv in zip(ar,br))
       for b in D)}
    return sorted(D)

def fast(n,L,profs):
    def words(n,b,A=()):
        if not n:yield A
        for i,(s,d,m,M) in enumerate(profs):
            if n>=s and b>=d:
                yield from words(n-s,b-d,A+(i,))
    T=64-n
    def whole(a):
        for i in range(len(a)):
            ss=mm=0
            for j in range(len(a)):
                s,d,m,M=profs[a[(i+j)%len(a)]]
                ss+=s;mm+=m
                if ss>L:break
                if mm>=T and mm>10:return True
        return False
    def exact(a):
        needed=False
        for flips in product(*[tuple(sorted({profs[i][3],flip(profs[i][3])})) for i in a]):
            if not covers(flips,L):
                needed=True
                return (False,None)
        return (True,needed)
    def covers(Ms,L):
        for i,M0 in enumerate(Ms):
            for j in range(len(M0)):
                for q in range(j,len(M0)):
                    if (M0[j][q]>>T)&1:return True
                old_b=M0[j][-1]
                used=len(M0)-j
                for ell in range(1,len(Ms)):
                    cur=Ms[(i+ell)%len(Ms)]
                    for j2 in range(len(cur)):
                        if used+j2+1>L:break
                        if (BitSum(old_b,cur[0][j2],T)>>T)&1:return True
                    used+=len(cur)
                    if used>L:break
                    old_b=BitSum(old_b,cur[0][-1],T)
        return False
    X=Y=Z=extended=0
    for a in words(n,143-2*n):
        if a>min(a[i:]+a[:i] for i in range(len(a))):continue
        X+=1
        if not whole(a):
            Y+=1
            good,extra=exact(a)
            Z+=not good
            extended+=bool(extra)
    assert Z==0
    print(n,L,X,Y,extended,Z)
    return X,Y


if __name__=='__main__':
    p=build()
    assert [fast(n,19,p) for n in range(46,64)]==[(2617,49),(2182,0),(1027,0),
       (817,0),(886,0),(297,0),(189,0),(295,0),(88,0),(28,0),(73,0),(25,0),
       (2,0),(12,0),(7,0),(0,0),(1,0),(1,0)]
