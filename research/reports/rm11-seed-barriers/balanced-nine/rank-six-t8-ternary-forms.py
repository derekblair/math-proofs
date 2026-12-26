"""Exact support census for the rank-six, weight-128 deviation-eight root."""
from itertools import combinations,product
from collections import Counter

expected={
 (4,2):{16:1,64:1},(4,3):{40:1},
 (5,3):{32:4,56:4},(5,4):{44:1},
 (6,3):{24:6,48:18},(6,4):{24:1,36:10,48:10,60:1},(6,5):{42:1},
 (7,3):{40:28,64:4},(7,4):{28:25,40:115,52:80},
 (7,5):{34:6,40:20,46:20,52:6},(7,6):{43:1},
 (8,3):{8:1,32:7,56:8},(8,4):{20:10,32:320,44:815,56:175},
 (8,5):{26:10,32:85,38:390,44:570,50:225,56:20},
 (8,6):{29:1,38:21,41:35,44:35,47:21,56:1},
}
obs={}
for n in range(4,9):
 for r in range((n-1).bit_length(),min(n-1,6)+1):
    B=(0,*[1<<i for i in range(r)])
    count=Counter()
    C=[[(-1)**((x&a).bit_count()) for a in range(1<<r)] for x in range(1<<r)]
    base=[sum(C[x][a] for x in B) for a in range(1<<r)]
    for E in combinations(sorted(set(range(1<<r))-set(B)),n-len(B)):
     for S in product((1,-1),repeat=len(E)):
        W=tuple(base[a]+sum(s*C[x][a] for x,s in zip(E,S)) for a in range(1<<r))
        w=(64>>r)*sum(u%3!=0 for u in W)
        count[w]+=1
        if n==8 and w<=28:
            assert {abs(x) for x in W} <= {0,4,8}
            assert all(x%3!=0 or x==0 for x in W)
            if r==3:assert W==(8,0,0,0,0,0,0,0)
    obs[n,r]=dict(count)
assert obs==expected
assert all(v>28 for (n,r),D in obs.items() if n==5 for v in D)
print('exact normalized forms:',sum(sum(D.values()) for D in obs.values()))
