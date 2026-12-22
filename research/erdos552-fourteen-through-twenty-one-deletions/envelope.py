from itertools import combinations
from functools import lru_cache
# Clapham–Flockhart–Sheehan, JGT 13 (1989), DOI 10.1002/jgt.3190130107.
ex=(0,0,1,3,4,6,7,9,11,13,16,18,21,24,27,30,33,36,39,42,46,50)
@lru_cache(None)
def parts(total,k,cap):
    if not k:return ((),) if not total else ()
    return tuple((i,)+p for i in range(min(total,cap),-1,-1)
                 for p in parts(total-i,k-1,i))
for r in range(14,22):
    allcaps=[]
    special=[]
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
                    if r in (15,19) and score>={15:18,19:28}[r]:special.append((n,a,b,z,g,cap))
                    best=max(best,score)
            allcaps.append(best)
            print(r,n,a,b,best)
    value=max(allcaps)
    print('TOTAL',r,value)
    if r in (15,19):
        assert special=={15:[(0,3,12,9,(3,3,3),21),(1,4,10,9,(3,2,2,2),16)],19:[(1,4,14,12,(3,3,3,3),27)]}[r]
        print('REQUIRES',r,special)
