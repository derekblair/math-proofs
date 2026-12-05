from itertools import combinations,product
from collections import Counter
def H(a):
    a=a[:]
    d=1
    while d<len(a):
        for x in range(len(a)):
            if not x&d:a[x],a[x|d]=a[x]+a[x|d],a[x]-a[x|d]
        d*=2
    return a
result=Counter()
for x,y in combinations([j for j in range(64) if j.bit_count()>=2],2):
    for a,b in product((1,-1),repeat=2):
        v=[0]*64
        for j in (0,1,2,4,8,16,32):v[j]=1
        v[x],v[y]=a,b
        row=[(t+1)%3-1 for t in H(v)]
        B=H(row)
        if not all(abs(t) in (2,6,10,14,18) for t in B):continue
        if sum(abs(t) not in (2,6) for t in B)>8:continue
        assert sum(t!=0 for t in row)==36
        assert Counter(B)=={-6:27,-2:9,6:27,18:1}
        result[tuple(sorted((x.bit_count(),y.bit_count())))+((x&y).bit_count(),a,b)]+=1
assert result=={(4,4,2,1,1):45,(4,5,3,1,1):60}
print(result)
