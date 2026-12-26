from collections import Counter

P={12,-4,-20,-36}
counts=Counter()
for j in range(2,7):
    x=(1<<j)-1
    for sign in (1,-1):
        a=[(7-2*y.bit_count()+sign*(-1)**((x&y).bit_count()%2)+130)%3-1 for y in range(64)]
        A=[2*sum(t*(-1)**((y&z).bit_count()%2) for y,t in enumerate(a)) for z in range(64)]
        if any(t%4 for t in A):
            continue
        for k in (10,12,14):
            h=(k-2)//2
            def allow(t,f):
                return any((-1)**(1+h//2+n//2+f)*(2*t-6*(k-2*n)) in P for n in range(h%2,k+1,2))
            if not allow(0,0):
                continue
            pairs=[(allow(t,0),allow(t,1)) for t in A]
            if any(not any(v) for v in pairs):
                continue
            for b in (0,1):
                for u in range(64):
                    if all(p[b^((u&y).bit_count()&1)] for y,p in enumerate(pairs)):
                        w=2*sum(t!=0 for t in a)
                        print(k,j,sign,w,b,u)
                        counts[k,j,sign,w,b,u]+=1
expected = {(k,j,-1,w,b,u):1 for k in (10,12,14)
            for j,w,b,u in [(2,88,1,60),(3,88,0,7),(4,76,0,48),(5,76,1,31),(6,112,1,0)]}
assert counts==expected
