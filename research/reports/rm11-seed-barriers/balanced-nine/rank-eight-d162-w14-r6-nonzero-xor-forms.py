from collections import Counter
P={4,12,20,36}
C=Counter()
for j in range(2,7):
    e=(1<<j)-1
    for sign in (1,-1):
        a=[(7-2*x.bit_count()+sign*(-1)**((e&x).bit_count()%2)+130)%3-1 for x in range(64)]
        A=[2*sum(t*(-1)**((y&x).bit_count()%2) for x,t in enumerate(a)) for y in range(64)]
        for k in (10,12):
            if all(any(abs(2*t-6*(k-2*n)) in P for n in range((k//2)%2,k+1,2)) for t in A):
                C[k,j,sign,2*sum(t!=0 for t in a)]+=1
expected = {(k,j,1,w):1 for k in (10,12) for j,w in [(2,82),(3,82),(4,94),(5,94),(6,58)]}
assert C == expected
for (k,j,s,w) in sorted(C):
    cap= {(10,58):3,(10,82):1,(10,94):1,(12,58):2}.get((k,w),-1)
    for occ in range(cap+1):
        print(k,occ,j,w,s)
