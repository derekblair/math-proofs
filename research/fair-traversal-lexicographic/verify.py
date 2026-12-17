#!/usr/bin/env python3
"""Small exact applications of the fair-cycle construction."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def canon(a,b):return tuple(sorted((a,b)))
def circulant(n,S):return sorted({canon(i,(i+j)%n) for i in range(n) for j in S})

def tours(n,edges):
    A=[[] for _ in range(n)];used=set()
    for j,(u,v) in enumerate(edges):
        A[u].append((v,j));A[v].append((u,j))
    st=[0];out=[]
    while st:
        u=st[-1]
        while A[u] and A[u][-1][1] in used:A[u].pop()
        if not A[u]:out.append(st.pop());continue
        v,j=A[u].pop();used.add(j);st.append(v)
    assert len(used)==len(edges) and out[0]==out[-1]
    return out[:-1]

def matchings(n,E):
    def go(U,M):
        if not U:
            yield M
            return
        u=min(U)
        for v in U-{u}:
            if canon(u,v) in E:yield from go(U-{u,v},M+[canon(u,v)])
    return list(go(set(range(n)),[]))

def layers(n,E,d):
    arcs={(a,b) for i,j in E for a,b in [(i,j),(j,i)]}
    for _ in range(d):
        m={}
        def add(i,seen):
            for j in range(n):
                if j in seen or (i,j) not in arcs:continue
                seen.add(j)
                if j not in m or add(m[j],seen):
                    m[j]=i;return True
            return False
        for i in range(n):assert add(i,set())
        direct={(i,j) for j,i in m.items()}
        arcs-=direct
        yield [canon(i,j) for i,j in direct]
    assert not arcs

def erase_cuts(m,r):
    for C in combinations(range(m),r):
        C=list(C)+[C[0]+m]
        yield [[j%m for j in range(u+1,v+1)] for u,v in zip(C,C[1:])]

def erase_path_cuts(m,r):
    for C in combinations(range(1,m),r-1):
        C=(0,)+C+(m,)
        yield [list(range(u,v)) for u,v in zip(C,C[1:])]

def lift(t,n,m,paths,E,inner=True):
    I=[iter(paths) for _ in range(n)]
    out=[(u,p) for u in t for p in next(I[u])]
    assert len(out)==n*m and len(set(out))==n*m
    inside=outside=0
    for (a,x),(b,y) in zip(out,out[1:]+out[:1]):
        if a!=b:
            assert canon(a,b) in E
            outside+=1
        else:
            assert inner and (x-y)%m in (1,m-1)
            inside+=1
    assert outside==len(t) and inside==n*m-len(t)

def test(n,E,m):
    E=set(E);d=2*len(E)//n;r=(d+1)//2
    base=[]
    if d%2==0:
        base=[list(E)]
    else:
        M=matchings(n,E)
        if len(set(map(Counter(sum(M,[])).get,E)))!=1:
            M=next(S for S in combinations(M,d) if set(sum((Counter(x) for x in S),Counter()).values())=={1}
                   and set(sum((Counter(x) for x in S),Counter()))==E)
        base=[list(E)+p for p in M]
    F=list(layers(n,E,d))
    assert set(Counter(sum(F,[])).values())=={2}
    for k in {r,m}:
        S=[b+f*(k-r) for b,f in product(base,F)]
        cnt=Counter(sum(S,[]))
        assert set(cnt)==E and all(Fraction(cnt[x],len(S))==Fraction(2*k,d) for x in E)
        for b in S:
            t=tours(n,b)
            assert set(Counter(t).values())=={k}
            for p in list(erase_cuts(m,k))[:7]+list(erase_path_cuts(m,k))[:7]:
                lift(t,n,m,p,E)
    if m>r:
        delta=2
        target=Fraction(m*m*d,m*d+delta)
        lam=(m-target)/(m-r)
        assert 0<=lam<=1
        ext=lam*Fraction(2*r,d*m*m)+(1-lam)*Fraction(2*m,d*m*m)
        inte=lam*Fraction(2*(m-r),m*delta)
        assert ext==inte
    return len(base)*len(F)

if __name__=="__main__":
    fixtures=[(4,list(combinations(range(4),2)),3),
              (5,circulant(5,[1]),3),
              (7,circulant(7,[1,2]),4),
              (6,[(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(0,3),(1,4),(2,5)],4),
              (10,[(i,(i+1)%5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)]+[(i,i+5) for i in range(5)],3)]
    print(sum(test(n,[canon(*e) for e in E],m) for n,E,m in fixtures),
          "Euler schedule pairs verified on", len(fixtures), "fixtures.")

# Unequal fibers of a five-rim wheel: center three units, each rim one.
n=6; E=circulant(5,[1])+[(i,5) for i in range(5)]
w=[1,1,1,1,1,3];D=5;s=5
assert all(sum(w[j] for j in range(n) if canon(i,j) in E)==D for i in range(n))
M=[e for u,v in E for e in [(u,v)]*(2*s*w[u]*w[v]//D)]
t=tours(n,M)
assert Counter(t)==dict(enumerate(s*x for x in w))
cnt=Counter(canon(u,v) for u,v in zip(t,t[1:]+t[:1]))
assert all(Fraction(cnt[u,v],s*s*w[u]*w[v])==Fraction(2,s*D) for u,v in E)
print("Unequal-fiber weighted wheel verified (40 expanded vertices).")
