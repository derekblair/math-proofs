from itertools import combinations,permutations,product
from functools import cache
import sys
V=tuple(range(12))
E=tuple(combinations(V,2))
I={e:i for i,e in enumerate(E)}
def g(v):return v^1 if v>=4 else v
J=[I[tuple(sorted((g(u),g(v))))]for u,v in E]
fixed=sum(1<<i for i in range(66)if J[i]==i)
assert fixed.bit_count()==10
def bits(x):
    while x:
        q=x&-x;x^=q
        yield q.bit_length()-1
def emap(p):return tuple(1<<I[tuple(sorted((p[u],p[v])))]for u,v in E)
def act(x,A):return sum(A[i]for i in bits(x))
@cache
def all_matchings():
    def rec(T):
        if not T:yield 0;return
        a,*R=T
        for i,b in enumerate(R):
            for x in rec(R[:i]+R[i+1:]):yield (1<<I[a,b])|x
    return tuple(rec(V))
def N():
    for q in permutations(range(4)):
       for p in permutations(range(4)):
          for z in product(range(2),repeat=3):
             sh=(0,)+z
             yield q+tuple(4+2*p[i]+(a^sh[i])for i in range(4)for a in range(2))
def packs():
    M=all_matchings();assert len(M)==10395
    G=tuple(1<<j for j in J)
    A=[];S=[]
    for m in M:
        h=act(m,G)
        if h==m:A.append(m)
        elif m<h and m&h==0:S.append((m,h))
    assert len(A)==75 and len(S)==1728
    valid=[]
    for i,j,k in combinations(range(len(A)),3):
        a,b,c=A[i],A[j],A[k]
        if (a&b)|(a&c)|(b&c)==0 and (a|b|c)&fixed==fixed:valid.append((i,j,k))
    assert len(valid)==len(set(valid))
    return A,S,valid
def classify():
    A,S,P=packs()
    ix={m:i for i,m in enumerate(A)}
    normals=[(emap(p))for p in N()]
    assert len(normals)==4608
    induced=[tuple(ix[act(m,K)]for m in A)for K in normals]
    left=set(P)
    tab=[]
    while left:
        r=min(left)
        spans=[tuple(sorted(m[i]for i in r))for m in induced]
        O=set(spans)
        assert O<=left
        left-=O
        stab=[T for T,p in zip(normals,spans)if p==r]
        assert len(stab)*len(O)==4608
        F=A[r[0]]|A[r[1]]|A[r[2]]
        starters=[(x,y)for x,y in S if not(F&(x|y))]
        tab.append((r,F,len(O),stab,starters))
    return A,S,P,tab
if __name__=='__main__':
    A,S,P,R=classify()
    print('invariant',len(A),'eligible',len(S),'packs',len(P),'classes',len(R))
    trans=sum(1<<I[i,i+1]for i in (4,6,8,10))
    for k,(r,F,n,T,S)in enumerate(R):
        print(k,r,sorted((A[i]&trans).bit_count()for i in r),n,len(T),len(S))
