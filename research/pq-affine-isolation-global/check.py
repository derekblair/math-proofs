from itertools import combinations, combinations_with_replacement
from math import prod, comb

def spot_bad_graph():
    pairs=0
    for r in (4,5,6):
        E=list(combinations(range(r),2))
        maximum=0
        for mask in range(1<<len(E)):
            es=[set(ab) for j,ab in enumerate(E) if mask>>j&1]
            if any(not(a&b) for a,b in combinations(es,2)):continue
            assert not es or set.intersection(*es) or (len(es)==3 and len(set.union(*es))==3)
            maximum=max(maximum,len(es))
            pairs+=1
        assert maximum==r-1
    return pairs

def partitions(n):
    def go(p):
        if len(p)==n:
            yield tuple(p)
            return
        for i in range(max(p)+2):yield from go(p+[i])
    return list(go([0]))

def toy_check():
    roster=range(4)
    P=partitions(4)
    cases=0; admissible=0
    for r in range(1,6):
        for tracks in combinations_with_replacement(P,r):
            N=[[{k for k in roster if k!=i and row[k]==row[i]} for row in tracks] for i in roster]
            U=[i for i in roster if all(N[i])]
            a=[sum(row.count(x)>1 for x in set(row)) for row in tracks]
            c=sum(len(set(row)) for row in tracks)
            for b in (1,2,3):
                ok=all(any(not (set(F)&w) for w in N[i]) for i in roster
                       for F in combinations([x for x in roster if x!=i],b))
                cases+=1
                if not ok:continue
                admissible+=1
                if r<=b: assert not U
                if not U:
                    assert c>=4+r-1
                    continue
                l=r-b+1
                for rs in combinations(range(r),l):
                    labels={tuple(tracks[j][i] for j in rs) for i in U}
                    assert len(labels)==len(U)
                    assert prod(a[j] for j in rs)>=len(U)
                if r==b+2 and r>=4:
                    count=0
                    for i in U:
                        private=sum(not (N[i][j]&N[i][k]) for j,k in combinations(range(r),2))
                        assert private>=(r-1)*(r-2)//2
                        count+=private
                    assert count<=sum(a[j]*a[k] for j,k in combinations(range(r),2))
                    assert sum(a)**2>=r*(r-2)*len(U)
    return cases,admissible

def ratio_ceiling(r,l,U):
    return next(a for a in range(1,r*U+1) if a**l>=r**l*U)

def pairceil(m,U):
    return next(a for a in range(1,m*U+1) if a*a>=m*U)

def lower(n,r,b):
    assert n==64
    if not b:return r
    if r<=b:return n+r-1
    if r==b+2 and r>=4:
        val=min(64-u+pairceil(r*(r-2),u) for u in range(1,65))
    else:
        val=min(64-u+ratio_ceiling(r,r-b+1,u) for u in range(1,65))
    return min(val,n+r-1)

def validate_table():
    assert [(r,b,lower(64,r,b)) for r,b in ((3,1),(4,2),(5,2),(5,3),(6,3),(7,3),(6,4),(7,4))]==[
        (3,1,12),(4,2,23),(5,2,15),(5,3,31),(6,3,17),(7,3,17),(6,4,40),(7,4,20)]
    # Explicit incumbent attainments, all lower bound competitors.
    cost=lambda r,s,c:r*64*(1088-320*s)+320*s*c
    out={}
    for s in range(4):
        for b in range(5):
            v,r=min((cost(r,s,lower(64,r,b)),r) for r in range(1,9))
            assert 9*64*(1088-320*s)>v
            exact=(r==1 and (b==0 or lower(64,r,b)==64)) or (r==b+1 and lower(64,r,b)==8*r)
            assert exact
            out[s,b]=(v,r)
    assert [out[3,b] for b in range(5)]==[(9152,1),(31744,2),(47616,3),(63488,4),(69632,1)]
    assert [out[2,b][0] for b in range(5)]==[29312,67584,69632,69632,69632]
    assert [out[1,b][0] for b in range(5)]==[49472,69632,69632,69632,69632]
    assert [out[0,b][0] for b in range(5)]==[69632]*5
    return out

if __name__=="__main__":
    print("exhaustive intersecting bad-graph supports:",spot_bad_graph())
    print("all four-receiver partition/budget tuples and admissible cases:",toy_check())
    out=validate_table()
    for s in (3,2,1,0): print("shared columns",s,"optimal (bytes, track count) at b=0..4:",[out[s,b] for b in range(5)])
    print("PASS exact all-track wire frontier")
