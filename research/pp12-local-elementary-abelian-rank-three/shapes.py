from itertools import combinations,product
G=tuple(range(8))
SUB=tuple(z for z in range(1,256,2) if all(z>>(x^y)&1 for x in G for y in G if z>>x&1 and z>>y&1))
GL=tuple(tuple((a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0) for x in G)
         for a,b,c in product(range(1,8),repeat=3) if len({0,a,b,c,a^b,a^c,b^c,a^b^c})==8)
assert len(SUB)==16 and len(GL)==168
def move(K,A):return sum(1<<A[x]for x in G if K>>x&1)
def w(K):return 8//K.bit_count()
def ok(S):return sum(w(K)for K in S)==12 and all(sum(w(K)for K in S if K>>x&1)<=4 for x in G[1:])
def standard(S):return min(tuple(sorted(move(K,A)for K in S))for A in GL)
def all_shapes():
    R=[]
    def dfs(S,j,remain,f):
        if not remain:R.append(S);return
        for i in range(j,len(SUB)):
            k=SUB[i];d=w(k)
            if remain<d:continue
            ff=tuple(f[x-1]+(d if k>>x&1 else 0)for x in G[1:])
            if max(ff)<=4:dfs(S+(k,),i,remain-d,ff)
    dfs((),0,12,(0,)*7)
    assert all(ok(S)for S in R)
    C=sorted({standard(S)for S in R})
    assert len(C)==10
    return len(R),C

def direct_shapes():
    U=1;ALL=255
    L=[k for k in SUB if k.bit_count()==2]; H=[k for k in SUB if k.bit_count()==4]
    l,m=L[:2]
    h,k=[p for p in H if not((l^1)&p or (m^1)&p)]
    a,b=[p for p in H if not (p&(l^1))][:2]
    z=(l^1).bit_length()-1; t=(m^1).bit_length()-1
    dep=1|(1<<(z^t))
    ind=next(k for k in L if k not in (l,m,dep))
    A=[(U,l),(U,a,a),(U,a,b),(U,a,ALL,ALL),(U,ALL,ALL,ALL,ALL),
       (l,m,dep),(l,m,ind),(l,m,h,h),(l,m,h,k),
       (l,*[p for p in H if not (p&(l^1))])]
    assert all(ok(S)for S in A)
    return sorted({standard(S)for S in A})

if __name__=='__main__':
    n,C=all_shapes()
    assert C==direct_shapes()
    print(n)
    for i,C0 in enumerate(C):print(i,C0,tuple(sorted(w(k)for k in C0)))
