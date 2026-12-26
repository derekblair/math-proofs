from itertools import product
from collections import Counter
def feasible(E,n,m,k):
    if not E:return True
    colorsL=[0]*n; colorsR=[0]*m; full=(1<<k)-1
    def search(left):
        if not left:return True
        p=min(range(len(left)),key=lambda i:(full&~(colorsL[left[i][0]]|colorsR[left[i][1]])).bit_count())
        x,y=left[p]
        bits=full&~(colorsL[x]|colorsR[y])
        while bits:
            bit=bits&-bits;bits^=bit
            colorsL[x]|=bit;colorsR[y]|=bit
            if search(left[:p]+left[p+1:]):return True
            colorsL[x]^=bit;colorsR[y]^=bit
        return False
    return search(E)
counts=Counter()
total=parallel=0
for n,m,limit in [(2,2,3),(3,3,2)]:
    for data in product(range(limit),repeat=n*m):
        E=[(i,j) for i in range(n) for j in range(m) for _ in range(data[i*m+j])]
        delta=max([sum(x==i for x,y in E) for i in range(n)]+[sum(y==j for x,y in E) for j in range(m)])
        assert feasible(E,n,m,delta)
        if delta:assert not feasible(E,n,m,delta-1)
        counts[delta]+=1;total+=1;parallel+=any(k>1 for k in data)
assert total==593 and parallel==65
for a,b in product(range(1,30),repeat=2):
    z=max(a,b)
    assert all(len({(i+j)%z for j in range(b)})==b for i in range(a))
    assert all(len({(i+j)%z for i in range(a)})==a for j in range(b))
print('catalogs',total,'parallel',parallel,'histogram',sorted(counts.items()),'rectangles',29**2)
