from itertools import permutations
from near_origin import cases,nm
from bridges import pressure,qcounts

L=tuple(x for x in range(256) if x.bit_count()%2==0 and x.bit_count()>=4)
P=tuple((a,b,*p,6,7) for a,b in ((0,1),(1,0)) for p in permutations(range(2,6)))
N={x:{y for y in L if (x^y).bit_count()==2} for x in range(256)}

def group(W):
    return [{x:nm(x,p) for x in L+tuple(W)} for p in P if {nm(x,p) for x in W}==set(W)]

def components(i):
    base,p=cases(11)[1][i]
    maps=group(base)
    front={base}
    while front:
        nxt=set()
        seen=set()
        for W in sorted(front):
            yield W,pressure(W)
            WW=set(W)
            for x in set().union(*(N[y] for y in W))-WW:
                z=tuple(sorted((*W,x)))
                if z in seen:continue
                if pressure(z)>8:continue
                orb={tuple(sorted(q[y] for y in z)) for q in maps}
                seen|=orb
                nxt.add(min(orb))
        front=nxt

def signature(W):
    from collections import Counter
    mult=Counter(qcounts(W).values())
    return tuple(mult[j] for j in (2,3,4))+tuple(sorted(sum((x^y).bit_count()==2 for y in W) for x in W))

def extensions(i, want, size=None, sig=None, rootdeg=None):
    assert want in (6,8)
    base=cases(11)[1][i][0]
    idx={x:j for j,x in enumerate(L)}
    vmask=(1<<len(L))-1
    near={x:sum(1<<idx[y] for y in N[x]) for x in range(256)}
    OK=[vmask^near[x]^(1<<idx[x]) for x in L]
    def en(U,k,Z):
        if k==0:
            yield tuple(sorted(Z));return
        while U.bit_count()>=k:
            b=U&-U;U^=b;j=b.bit_length()-1
            yield from en(U&OK[j],k-1,(*Z,L[j]))
    reps=[];total=0;good=0
    G=group(base)
    for W,p in components(i):
        if p!=want or size is not None and len(W)!=size or sig is not None and signature(W)!=sig:continue
        if rootdeg is not None and tuple(sum((x^y).bit_count()==2 for y in W) for x in base)!=rootdeg:continue
        U=vmask
        for x in W:
            U&=~near[x]
            if x in idx:U&=~(1<<idx[x])
        need=13-len(W)
        st=[s for s in G if tuple(sorted(s[x] for x in W))==W]
        if want==8:
            found=set(en(U,need,()))
        else:
            found=set()
            V=U
            while V:
                b=V&-V;V^=b;j=b.bit_length()-1
                Q=V&near[L[j]]
                while Q:
                    t=Q&-Q;Q^=t;k=t.bit_length()-1
                    found.update(en(U&OK[j]&OK[k],need-2,(L[j],L[k])))
        if found:good+=1
        seen=set(); total+=len(found)
        for Z in sorted(found):
            if Z in seen:continue
            orb={tuple(sorted(s[x] for x in Z)) for s in st}
            assert orb<=found
            seen|=orb
            reps.append(tuple(sorted((*W,*Z))))
        assert seen==found
    return reps,total,good
