"""Exact local restrictions for m=24, rank-four weight-160 profile."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product


def q(a):
    return bool(a&1 and a&2)^bool(a&4 and a&8)^bool(a>>2&1)^bool(a>>3&1)


A=tuple(a for a in range(16) if q(a))
Z=tuple(a for a in range(16) if not q(a))
H=tuple(tuple(1-2*((a&x).bit_count()&1) for x in range(16)) for a in range(16))


def transform(v):
    return tuple(sum(x*y for x,y in zip(row,v)) for row in H)


@lru_cache(None)
def local(star=None,b=0):
    out=set()
    for p in product((0,-1,1),repeat=6):
        v=[0]*16
        for a,s in zip(Z,p):v[a]=s
        if star is not None:v[star]=-b
        u=tuple((x+1)%3-1 for x in transform(v))
        J=transform(u)
        w=sum(t!=0 for t in u)
        assert sum(t*t for t in J)==16*w
        out.add((w,J))
    return out


def flat_branch():
    cols=defaultdict(set)
    spare=defaultdict(set)
    types=set()
    for w,J in local():
        e=sum(J[a]**2 for a in A)
        row=tuple(J[a]**2//4 for a in Z)
        assert all(J[a]%2==0 for a in Z) or e==90
        types.add((w,e))
        if e==144:
            nz=tuple(a for a in A if J[a])
            assert ({abs(J[a]) for a in nz}=={6} and len(nz)==4 and w==10) or (len(nz)==1 and abs(J[nz[0]])==12 and w==12)
            cols[nz].add(row)
        elif not e:spare[w].add(row)
    assert types=={(0,0),(6,0),(8,0),(10,144),(11,90),(12,144),(15,90),(16,0)}
    # Total active energy 1440 and support 112 force ten energy-144
    # fibers and no energy-90 fibers; the balance of weights is 12.
    assert { (a,b) for a in range(16) for b in range(16-a)
             if 90*a+144*b==1440 and 11*a+10*b<=112} == {(0,10)}
    placements={}
    for n12 in range(7):
        extra=[]
        for u in range(3):
            for v in range(2):
                if 6*u+8*v+2*n12==12:extra.append([6]*u+[8]*v)
        if extra:placements[n12]=extra
    assert placements=={0:[[6,6]],2:[[8]],3:[[6]],6:[[]]}

    @lru_cache(None)
    def cover(S):
        Q=[k for k in cols if len(k)==4 and set(k)<=set(S)]
        cap={a:4 for a in S}
        out=[]
        def go(at,R):
            if len(R)==len(S):
                assert not any(cap.values())
                out.append(tuple(R))
                return
            for i in range(at,len(Q)):
                v=Q[i]
                if any(not cap[a] for a in v):continue
                for a in v:cap[a]-=1
                go(i,R+[v])
                for a in v:cap[a]+=1
        go(0,[])
        return out

    def possible(seq):
        cur={(0,)*6}
        for row in seq:
            cur={v for a in cur for b in row for v in [tuple(x+y for x,y in zip(a,b))]
                 if all(x<=cap for x,cap in zip(v,(12,16,16,16,16,16)))}
            if not cur:return False
        return any(sum(v)==88 and all(x%2==0 for x in v) for v in cur)

    ans=Counter()
    for n12,extra in placements.items():
        for T in combinations(A,n12):
            S=tuple(a for a in A if a not in T)
            for Q in cover(S):
                ans[n12,'covers']+=1
                opts=[cols[(a,)] for a in T]+[cols[q] for q in Q]
                if any(possible(opts+[spare[w] for w in ex]) for ex in extra):
                    ans[n12,'energy']+=1
    assert ans==Counter({(2,'covers'):45,(0,'covers'):27,(6,'covers'):15,(0,'energy'):6,(6,'energy'):5})
    print('flat',sorted(ans.items()))


def k2_branch():
    za=(-5,-5,0,72,0,-16,0,0,0,-128,0)
    zb=(0,1,0,0,0,2,-1,0,0,-8,0)
    zc=(0,1,0,0,0,0,-1,0,0,-4,0)
    ia=(0,0,0,0,0,0,1,0,-9,0,0)
    ib=(-5,-1,0,72,0,-8,-4,0,-342,-160,-34)
    ic=(-11,279,0,90,0,-414,-290,684,0,0,0)
    checks=0
    for star in A:
        for masses,certs in [((7,0,8,0),[za]*5+[zb]*2+[zc]),
                             ((3,4,4,4),[ia]*2+[ib]*5+[ic])]:
            X=[]
            for i,((b,par),n) in enumerate(zip(product(range(2),repeat=2),masses)):
                if not n:continue
                for w,J in local(star,b):
                    if w%2!=par:continue
                    j=J[star]
                    X.append((sum(J[x]**2 for x in A if x!=star),j*j,J[0]**2,w,
                              j if not b else 0,j if b else 0,j*j if not b else 0,
                              *(int(i==k) for k in range(4))))
            assert X
            for a,y in enumerate(certs):
                rhs=(1296,128,48,112,0,4,18*a,*masses)
                assert sum(x*v for x,v in zip(y,rhs))<0
                assert all(sum(x*v for x,v in zip(y,row))>=0 for row in X)
                checks+=1
    assert checks==160
    assert all(abs(J[star])!=11 for star in A for w,J in local(star,1) if w%2)
    # On p=0 all J_star entries are now divisible by 6. For a even,
    # the count a/2 of magnitude-six entries must be even, since the
    # transformed value at zero is zero. No magnitude 12 fits E<=126.
    assert [a for a in range(8) if 18*a%36==0 and (18*a//36)%2==0]==[0,4]
    for a,expected in [
        (0,{(-7,-1,-1,-1,-1,5,5,5),(-1,-1,-1,-1,-1,-1,-1,11)}),
        (4,{(-1,-1,-1,-1,-1,-1,5,5)}),
    ]:
        vals=[t for t in range(-11,12) if t%2 and t%3==2]
        from itertools import combinations_with_replacement
        hit={S for S in combinations_with_replacement(vals,8) if sum(S)==4 and sum(x*x for x in S)==128-18*a}
        assert hit==expected
    print('k=2',checks,'exact separating inequalities; parity forced equal to p')


if __name__=='__main__':
    flat_branch()
    k2_branch()
