from itertools import product
pairs=((0,1),(0,2),(1,2))
for n,lims in [(3,(1,1,1)),(7,(2,2,3)),(15,(3,3,5))]:
    admitted=[]
    for c in product((0,1),repeat=3):
        deg=[0,0,0]
        for (i,j),m in zip(pairs,lims):
            par=(15-m)%2   # sample 2^k−1−m, parity independent of k>=2
            assert all((2**k-1-m)%2==par for k in range(2,11))
            if (c[i]^c[j])==par:
                deg[i]+=1;deg[j]+=1
        if all(deg):admitted.append(c)
    exp=[(0,1,1),(1,0,0)] if n==7 else [(0,0,0),(1,1,1)]
    assert admitted==exp
    print(n,admitted)
