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

def dominates(a,b):
    # Every route guaranteed by a is guaranteed by b, up to reflection;
    # equal support size and no more optimistic deficit required.
    return a[0]==b[0] and a[1]<=b[1] and any(
        all(x&y==x for ar,br in zip(a[3],M) for x,y in zip(ar,br))
        for M in (b[3],flip(b[3])))

def compatible(p,idx,extra):
    return {i for i in range(1,37) if row(i)[1]<=p[idx][1]+extra
            and dominates(p[idx],row(i))}

def special_hypotheses(p):
    D42=143-2*42
    # Six size-six blocks of the locally symmetric 5,3,9,3,5 type.
    assert (p[0][:3],p[14][:3],p[16][:3])==((1,22,0),(5,32,3),(6,0,6))
    assert (p[2][:3],p[6][:3])==((2,32,0),(4,22,3))
    room=D42-54
    assert room==5
    assert compatible(p,14,room)=={28,34}
    assert compatible(p,16,room)=={30}
    assert compatible(p,2,room)=={2}
    assert compatible(p,6,room)=={26}
    assert C[29][0]==(5,3,9,3,5) and C[25][0]==(9,3,5)
    assert refine[28]==(9,3,5)
    assert C[33][0]==(3,9,3,6)  # two nonadjacent triangle detours are disjoint
    assert p[14][3]==((1,1,1,1,15),(1,1,1,1,1),(1,1,1,1,1),(1,1,1,1,1),(1,1,1,1,1))
    assert profiles((5,))==[0,3]
    print('42 residual provenance: {singleton, 28/34, six 30} or {2,26,six30}')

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
                if n!=42:return (False,None)
                if sorted(a)==[0,14]+[16]*6:
                    q=a.index(14)
                    weakened=[list(row) for row in flips[q]]
                    weakened[0][-1] &= 7
                    W=tuple(map(tuple,weakened))
                    if not covers(flips[:q]+(W,)+flips[q+1:],L+1):return (False,None)
                elif sorted(a)==[2,6]+[16]*6:
                    q=a.index(2)
                    W=((1,9),(1,1))
                    if not covers(flips[:q]+(W,)+flips[q+1:],L+1):return (False,None)
                else:return (False,None)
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
    assert not Z and extended==(6 if n==42 else 0)
    print(n,L,X,Y,extended,Z)
    return X,Y

if __name__=='__main__':
 p=build()
 print('effective',len(p),[(s,d,m) for s,d,m,_ in p])
 special_hypotheses(p)
 assert [fast(n,22,p) for n in range(42,56)]==[(8304,4044),(6612,968),(4809,133),(3191,1),(2617,0),(2182,0),(1027,0),(817,0),(886,0),(297,0),(189,0),(295,0),(88,0),(28,0)]
