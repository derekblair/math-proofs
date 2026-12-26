from itertools import product
G=tuple(range(4))
SUB=tuple(z for z in range(1,16,2) if all(z>>(x^y)&1 for x in G for y in G if z>>x&1 and z>>y&1))
GL=tuple((0,a,b,a^b)for a,b in product(range(1,4),repeat=2)if a!=b)
assert len(SUB)==5 and len(GL)==6
def move(K,A):return sum(1<<A[x]for x in G if K>>x&1)
def w(K):return 4//K.bit_count()
def ok(S):return sum(w(K)for K in S)==12 and all(sum(w(K)for K in S if K>>x&1)<=4 for x in G[1:])
def standard(S):return min(tuple(sorted(move(K,A) for K in S))for A in GL)
def all_shapes():
    R=[]
    def dfs(S,j,remain,f):
        if not remain:R.append(S);return
        for i in range(j,len(SUB)):
            k=SUB[i];d=w(k)
            if remain<d:continue
            ff=tuple(f[x-1]+(d if k>>x&1 else 0)for x in G[1:])
            if max(ff)<=4:dfs(S+(k,),i,remain-d,ff)
    dfs((),0,12,(0,)*3)
    assert all(ok(S)for S in R)
    C=sorted({standard(S)for S in R})
    assert len(C)==9
    return len(R),C
def direct_shapes():
    shapes=[]
    for c in (0,2,4):
      for a in range(4):
       for x,y,z in product(range(3),repeat=3):
        if x<y or y<z or c+2*x>4 or 4*a+2*(x+y+z)+c!=12:continue
        S=(1,)*a+(3,)*x+(5,)*y+(9,)*z+(15,)*c
        assert ok(S)
        shapes.append(S)
    return sorted(shapes)
if __name__=='__main__':
    n,C=all_shapes()
    assert C==direct_shapes()
    print(n)
    for i,S in enumerate(C):print(i,S,tuple(sorted(w(k)for k in S)))
