from itertools import product
from functools import lru_cache

def optimize(rectangles,goal):
 @lru_cache(None)
 def walk(u):
    if not u:return 0
    p=u&-u
    return 1+min(walk(u&~z) for z in rectangles if z&p)
 return walk(goal)

def solve(n, cols, maximal):
 m=len(cols)
 ones=sum(1 << (i*m+j) for i in range(n) for j,L in enumerate(cols) if L>>i&1)
 R=[]
 for H in range(1,1<<n):
    allowed=sum(1<<j for j,L in enumerate(cols) if H&L==H)
    Q=allowed
    while Q:
        R.append(sum(1<<(i*m+j) for i in range(n) for j in range(m) if H>>i&1 and Q>>j&1))
        if maximal:break
        Q=(Q-1)&allowed
 return optimize(R,ones)

cases=extra=0
for n in range(1,4):
 for m in range(1,4):
    for cols in product(range(1<<n),repeat=m):
        z=solve(n,cols,True)
        assert z==solve(n,cols,False)
        cases+=1
        union=0
        for L in cols:union|=L
        if union==(1<<n)-1:
            assert z==solve(n,cols+(union,),False)
            extra+=1
print("matrix_covers",cases,"no_raw_column_controls",extra)
