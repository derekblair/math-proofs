"""Exact cut identity and degree-two-root boundary controls."""
from fractions import Fraction
from itertools import combinations

def check(n,E):
    assert len(E)==len(set(tuple(sorted(e)) for e in E))
    assert all(0<=a<n and 0<=b<n and a!=b for a,b in E)
    def connected(skip=None):
        seen={0}; q=[0]
        for a in q:
            for i,(u,v) in enumerate(E):
                b=v if a==u else u if a==v else -1
                if i!=skip and b>=0 and b not in seen:
                    seen.add(b);q.append(b)
        return len(seen)==n
    assert connected()
    use=[sum(1<<i for i,e in enumerate(E)if v in e) for v in range(n)]
    L=[(i,j)for i,j in combinations(range(len(E)),2) if set(E[i])&set(E[j])]
    deg=tuple(x.bit_count()for x in use)
    bridges=[i for i in range(len(E))if not connected(i)]
    def cut(S):return sum(((S>>i)^(S>>j))&1 for i,j in L)
    return use,L,deg,bridges,cut

k4=list(combinations(range(4),2))
cube=[(i,i^(1<<b))for i in range(8)for b in range(3)if not (i>>b)&1]
def block(off):
    return [(u+off,v+off)for u,v in k4 if (u,v)!=(0,1)]+[(off,off+4),(off+1,off+4)]
br=block(0)+block(5)+[(4,9)]
count=0
for n,E,expected in [(4,k4,4),(8,cube,4),(10,br,2)]:
    U,L,deg,bridges,cut=check(n,E)
    assert set(deg)=={3} and bool(bridges)==(expected==2)
    mn=100
    for S in range(1,(1<<len(E))-1):
        C=cut(S)
        assert C==sum((k:=(S&s).bit_count())*(d-k)for s,d in zip(U,deg))
        mn=min(mn,C);count+=1
    assert mn==expected,(n,mn)

Q=[(j,(j+1)%6)for j in range(6)for _ in range(3 if j%2==0 else 1)]
F=[e for i,(x,y) in enumerate(Q,6)for e in [(x,i),(y,i)]]
U,L,deg,bridges,cut=check(18,F)
assert not bridges and set(deg)=={2,4}
assert len(F)==24 and all(sum(i in e for e in L)==4 for i in range(24))
S=U[0]|U[1]
assert S.bit_count()==8 and cut(S)==2
assert cut(S)*4*Fraction(2,9)==Fraction(16,9)<2
print(count,"exact cubic line-cut identity checks; bridgeless (2,4) boundary crossing = 16/9")
