from collections import Counter
from itertools import product
from random import Random
P=65521

def det(A,p=P):
    B=[r[:] for r in A];z=1
    for j in range(len(B)):
        i=next((i for i in range(j,len(B)) if B[i][j]),None)
        if i is None:return 0
        if i!=j:B[i],B[j]=B[j],B[i];z=-z
        v=B[j][j];z=z*v%p;iv=pow(v,-1,p)
        for i in range(j+1,len(B)):
            x=B[i][j]*iv%p
            if x:
                for k in range(j+1,len(B)):B[i][k]=(B[i][k]-x*B[j][k])%p
    return z%p

def opts_to_map(opts):
    return {tuple(sorted(e)):c for c,L in enumerate(opts) for e in L}

def verify_factor(n,color,F):
    deg=[0]*n;found=set()
    assert len(F)==n and len(set(F))==n
    for u,v in F:
        c=color[u,v]
        assert u<v and c not in found
        found.add(c);deg[u]+=1;deg[v]+=1
    assert len(found)==n and deg==[2]*n

def search(opts,seed,repeat=2,force_negative=False):
    n=len(opts);color=opts_to_map(opts);allv=(1<<n)-1
    assert sum(map(len,opts))==len(color)
    rng=Random(seed);counts=Counter();accepted=Counter();queried=Counter();out=[]
    def positive(rows,cols,used,pivot):  # masks of occupied rows/cols/colors
        remaining=n-rows.bit_count();queried[remaining]+=1
        assert remaining==n-cols.bit_count()==n-used.bit_count()
        U=[u for u in range(n) if not (rows>>u&1)]
        V=[v for v in range(n) if not (cols>>v&1)]
        C={c:i for i,c in enumerate(c for c in range(n) if not (used>>c&1))}
        candidates=[]
        for i,u in enumerate(U):
            for j,v in enumerate(V):
                if pivot is not None and v==pivot[0] and u<=pivot[1]:continue
                c=color.get(tuple(sorted((u,v))))
                if c in C:candidates.append((i,j,C[c]))
        for _ in range(repeat):
            # Fresh private arc weights, held fixed across subsets within trial.
            sample=[(i,j,k,rng.randrange(P)) for i,j,k in candidates]
            score=0
            for mask in range(1<<remaining):
                A=[[0]*remaining for _ in range(remaining)]
                for i,j,k,w in sample:
                    if mask>>k&1:A[i][j]=w
                score+=(-1 if (remaining-mask.bit_count())&1 else 1)*det(A)
                counts['determinants']+=1
            if score%P:
                return not (force_negative and rng.randrange(5)==0)
        return False
    path=[]
    def go(rows,cols,used,anchor=None,first=None,last=None):
        d=len(path)
        assert d==rows.bit_count()==cols.bit_count()==used.bit_count()
        if d==n:
            assert anchor is None
            F=tuple(sorted(tuple(sorted(e)) for e in path))
            verify_factor(n,color,F);out.append(F)
            return
        pivot=None if anchor is None else (anchor,first)
        if not positive(rows,cols,used,pivot):return
        accepted[d]+=1
        u=next(v for v in range(n) if not (rows>>v&1)) if anchor is None else last
        assert not (rows>>u&1)
        if anchor is None:assert not (cols>>u&1)
        for v in range(n):
            if (cols>>v&1) or u==v:continue
            c=color.get(tuple(sorted((u,v))))
            if c is None or used>>c&1:continue
            if v==anchor and u<=first:continue
            nr,nc,nk=rows|(1<<u),cols|(1<<v),used|(1<<c)
            path.append((u,v))
            if anchor is None:go(nr,nc,nk,u,v,v)
            elif v==anchor:go(nr,nc,nk)
            else:go(nr,nc,nk,anchor,first,v)
            path.pop()
    go(0,0,0)
    assert len(out)==len(set(out))
    return set(out),counts,accepted,queried

def rr(n):
    row=list(range(n));out=[]
    for _ in range(n-1):
        out.append([tuple(sorted((row[i],row[n-1-i]))) for i in range(n//2)])
        row=[row[0],row[-1],*row[1:-1]]
    return out

def literal(opts):
    n=len(opts);out=set()
    for seq in product(*opts):
        z=[0]*n
        for u,v in seq:z[u]+=1;z[v]+=1
        if z==[2]*n:out.add(tuple(sorted(seq)))
    return out

def explicit_disconnected():
    # Factor subinstance consisting of exactly a 3-cycle plus a 4-cycle.
    E=[(0,2),(1,2),(0,1),(3,6),(3,4),(4,5),(5,6)]
    opts=[[tuple(sorted(e))] for e in E]
    want=literal(opts)
    got,_,a,_=search(opts,1)
    assert got==want and len(got)==1 and max(a.values())==1

def test():
    rng=Random(1291992);cases=nonempty=0;z=0
    for n in (3,5,7):
        base=rr(n+1)
        for k in range(12):
            mask=[[e for e in L if n not in e and (k==0 or rng.randrange(5)<4)] for L in base]
            want=literal(mask)
            got,work,live,query=search(mask,4444+cases)
            assert got==want,(n,k,len(got),len(want))
            assert all(v<=len(want) for v in live.values())
            assert all(v<=n*max(1,len(want)) for v in query.values())
            if (k%3)==0:
                pruned,w,a,q=search(mask,915+cases,force_negative=True)
                assert pruned<=want and all(v<=len(want) for v in a.values())
            cases+=1;nonempty+=bool(want);z+=len(want)
    explicit_disconnected()
    assert 0<nonempty<cases
    print('PASS',cases,'exact family comparisons;',nonempty,'nonempty;',z,'distinct emitted; canonical disconnected case, artificial false negatives')
if __name__=='__main__':test()
