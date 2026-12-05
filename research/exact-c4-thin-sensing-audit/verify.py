from itertools import combinations,product
from random import Random
from math import prod
r=Random(4197)

def plain(v,E):
    z=0
    for a,b,c,d in combinations(range(v),4):
        for u,x,y,t in [(a,b,c,d),(a,b,d,c),(a,c,b,d)]:
            z+=all(tuple(sorted(q)) in E for q in [(u,x),(x,y),(y,t),(t,u)])
    return z

def test(n,G):
    W=[[G.get(tuple(sorted((i,j))),0) for j in range(n)] for i in range(n)]
    by_layer=[]
    for l in range(4):
        m=(l+1)%4
        by_layer.append({tuple(sorted((l*n+i,m*n+j))) for i in range(n) for j in range(n) if W[i][j]})
    trace=sum(W[i][j]*W[j][k]*W[k][l]*W[l][i] for i,j,k,l in product(range(n),repeat=4))
    b=2*sum(sum(w*w for w in row)**2 for row in W)-sum(w**4 for row in W for w in row)
    direct=0
    for a,b1,c,d in combinations(range(n),4):
        for i,j,k,l in [(a,b1,c,d),(a,b1,d,c),(a,c,b1,d)]:
            direct+=W[i][j]*W[j][k]*W[k][l]*W[l][i]
    assert trace-b==8*direct
    lift=sum((-1)**(4-mask.bit_count())*plain(4*n,set.union(set(),*(layer for i,layer in enumerate(by_layer) if mask>>i&1))) for mask in range(16))
    assert lift==sum(bool(W[i][j]*W[j][k]*W[k][l]*W[l][i]) for i,j,k,l in product(range(n),repeat=4))
    # Expand signed digits of independent layer relations with different chosen signs.
    values={(i,j):[(1 if W[i][j]>0 else -1)*2**b0 for b0 in range(3)
                 if (abs(W[i][j])>>b0)&1] for i in range(n) for j in range(n)}
    assert trace==sum(prod(d0) for i,j,k,l in product(range(n),repeat=4) for d0 in
                product(*(values[i0,j0] for i0,j0 in [(i,j),(j,k),(k,l),(l,i)])))

for _ in range(90):
    n=r.randrange(3,6)
    G={e:r.randrange(-7,8) for e in combinations(range(n),2) if r.randrange(3)}
    test(n,G)
print('90 literal four-copy/inclusion-exclusion and signed trace controls PASS')

# Kernel witness on a literal full-rank three-by-three mask over F_101.
P=((1,0,5),(0,1,7))
M=((1,0,0),(0,1,0),(0,0,1))
w=(-5,-7,1)
assert all(sum(a*b for a,b in zip(w,row))%101==0 for row in P)
assert [sum(w[i]*M[i][j] for i in range(3))%101 for j in range(3)]!=[0]*3
print('literal projection kernel distinction PASS')
