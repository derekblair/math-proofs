from itertools import combinations
from functools import lru_cache
# Clapham–Flockhart–Sheehan, JGT 13 (1989), DOI 10.1002/jgt.3190130107.
ex=(0,0,1,3,4,6,7,9,11,13,16,18,21,24)
@lru_cache(None)
def parts(total,k,cap):
    if not k:return ((),) if not total else ()
    return tuple((i,)+p for i in range(min(total,cap),-1,-1)
                 for p in parts(total-i,k-1,i))
for r in [13]:
    allcaps=[]
    top=[]
    for n in [0,1]:
        for a in range(r+1-n):
            b=r-a-n
            best=-100
            for z in range(b+1):
                for g in parts(z,a,z):
                    rest=b-z
                    cap=min([ex[b],ex[rest]+sum(min(i,j) for i,j in combinations(g,2))+
                             rest*sum(i>0 for i in g)]+[ex[b-i]+b-i for i in g if i])
                    if b==5 and max(g,default=0)>=2:cap=min(cap,5)
                    score=cap+z+n*a-b-n
                    if score>=13:top.append((n,a,b,z,g,13-z-n*a+b+n))
                    best=max(best,score)
            allcaps.append(best)
            print(r,n,a,b,best)
    value=max(allcaps)
    print('TOTAL',r,value)
    print("ABOVE",r,top)
    expected = [
        (0,2,11,6,(3,3),18),
        (0,3,10,7,(3,3,1),16),
        (0,3,10,7,(3,2,2),16),
        (1,3,9,7,(3,2,2),13),
        (1,4,8,7,(3,2,1,1),11),
        (1,4,8,7,(2,2,2,1),11),
        (1,4,8,8,(2,2,2,2),10),
        (1,5,7,7,(2,2,2,1,0),9),
        (1,5,7,7,(2,2,1,1,1),9),
    ]
    assert sorted(top)==sorted(expected)
