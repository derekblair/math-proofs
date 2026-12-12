"""Exact integer relaxation; the maximizing row is not asserted to be a map."""
from itertools import product
def need(d,k): return 2 if d>k+7 else int(d>k+5)
best=(-1,None)
rows=0
for d5,d6,d7,d9 in product(range(19),repeat=4):
    d=d5+d6+d7+d9
    if not 3<=d<=18: continue
    kmin=next(k for k,value in zip((5,6,7,9),(d5,d6,d7,d9)) if value)
    if d>kmin+2*(9 if d9 else 7)-9: continue
    if sum(need(d,k)*c for k,c in ((5,d5),(6,d6),(7,d7)))>9*d9: continue
    for a in range(4*d6//5+1):
        for b in range(min(5*d7//2,7*d9//2)+1):
            e=d5+a+b-d7-3*d9-6             # l + 3m
            for m in range(e//3+1):
                l=e-3*m
                h=(7*d9+9*m-2*b)//2        # maximizing feasible h
                if h<0: continue
                rows+=1
                n=2*(d+a+b+h+l+m)-2
                if n>best[0]: best=(n,(d5,d6,d7,d9,a,b,h,l,m))
assert best[0]==40
print('relaxed rows',rows,'maximum',best[0],'one maximizing row',best[1])
