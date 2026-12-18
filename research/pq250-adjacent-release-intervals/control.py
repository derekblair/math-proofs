from itertools import combinations

def span(rows):
    s={0}
    for x in rows:
        s |= {y^x for y in s}
    return s

def sub(mask):
    x=mask
    while True:
        yield x
        if not x: return
        x=(x-1)&mask

def components(n, edges):
    blocks=[1<<i for i in range(n)]
    for i,j in edges:
        a=next(x for x in blocks if x>>i&1)
        b=next(x for x in blocks if x>>j&1)
        if a!=b:
            blocks.remove(a); blocks.remove(b); blocks.append(a|b)
    return blocks

def intervals(n):
    return [(1<<b)-(1<<a) for a in range(n) for b in range(a+1,n+1)]

N=0
for n in range(1,6):
    K=(1<<n)-1
    I=intervals(n)
    E=list(zip(range(n-1),range(1,n)))
    for q in range(1<<len(E)):
        ee=[e for j,e in enumerate(E) if q>>j&1]
        rr=[(1<<i)|(1<<j) for i,j in ee]
        blocks=components(n,ee)
        assert all(x in I for x in blocks)
        for archive in range(1<<n):
            for singleton in range(1<<n):
                rows=rr+[1<<i for i in range(n) if singleton>>i&1]
                s=span(rows+[1<<i for i in range(n) if archive>>i&1])
                legal=[(h,span([x&h for x in rows])) for h in I if not h&archive]
                for t in range(1<<n):
                    assert (t not in s)==any(not h&(archive|singleton) and (t&h).bit_count()%2 for h in blocks)
                    assert (t not in s)==any(t&h not in v for h,v in legal)
                    N+=1

G=M=0
for n in range(1,5):
    K=(1<<n)-1
    E=list(combinations(range(n),2))
    for bits in range(1<<len(E)):
        ee=[e for j,e in enumerate(E) if bits>>j&1]
        G+=1
        for H in range(1,K+1):
            internal=[e for e in ee if all(H>>i&1 for i in e)]
            if H not in components(n,internal): continue
            rr=[(1<<i)|(1<<j) for i,j in internal]
            t=H&-H
            assert [J for J in sub(H) if t&J not in span([x&J for x in rr])]==[H]
            M+=1

S=0
for n in range(1,8):
    K=(1<<n)-1
    for H in intervals(n):
        ee=[(1<<i)|(1<<(i+1)) for i in range(n-1) if (H>>i&3)==3]
        singleton=[1<<i for i in range(n) if not H>>i&1]
        t=H&-H
        assert t not in span(ee+singleton)
        legal=[J for J in sub(K) if t&J not in span([x&J for x in ee+singleton])]
        assert sorted(legal)==sorted(J for J in sub(K) if J&H==H)
        S+=1

W=0
for n in range(1,11):
    I=intervals(n)
    for s in range(1<<n):
        g=0
        diff=0
        for i in range(n+1):
            if i<n and not s>>i&1: g+=1
            else:
                diff+=g*(g+1)//2
                g=0
        assert len(I)-diff==sum(bool(x&s) for x in I)
        W+=1
print(f'path_target_transcripts={N} graphs={G} forced_witnesses={M} singleton_only_histories={S} weight_masks={W}')
