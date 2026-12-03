from itertools import combinations_with_replacement, product
from collections import Counter
P={12,-4,-20,-36}
def H(a):
    a=a[:];d=1
    while d<len(a):
        for x in range(len(a)):
            if not x&d:a[x],a[x|d]=a[x]+a[x|d],a[x]-a[x|d]
        d*=2
    return a
def phaseok(k,t,b):
    h=(k-2)//2
    return any((-1)**(1+h//2+n//2+b)*(2*t-6*(k-2*n)) in P for n in range(h%2,k+1,2))
def halfok(k,t):
    return any((z:=2*t-6*(k-2*n)) in P or -z in P for n in range((k//2)%2,k+1,2))
rules={(k,t,b):phaseok(k,t,b) for k in (6,8,10) for t in range(-128,129) for b in (0,1)}
half={(k,t):halfok(k,t) for k in (6,8,10) for t in range(-128,129)}
for r in (5,6):
    L=1<<r;extra=9-r
    for pat in combinations_with_replacement(range(1<<extra),r):
        E=tuple(sum(((row>>j)&1)<<i for i,row in enumerate(pat)) for j in range(extra))
        if len(set(E))!=extra or any(x.bit_count()<2 for x in E):continue
        for S in product((1,-1),repeat=extra):
            v=[0]*L;v[0]=1
            for i in range(r):v[1<<i]=1
            for x,t in zip(E,S):v[x]=t
            a=[(((-1)**r*t+1)%3)-1 for t in H(v)]
            w=(128//L)*sum(t!=0 for t in a)
            A=[(128//L)*t for t in H(a)]
            for k in (6,8,10):
                if r==5:
                    if all(rules[k,t,1] for t in A): print(r,k,w,*E,*S,1,0)
                else:
                    if A[0]%4==2 and all(half[k,t] for t in A): print(r,k,w,*E,*S,2,0)
                    if A[0]%4:continue
                    valid=[(rules[k,t,0],rules[k,t,1]) for t in A]
                    if not all(any(v) for v in valid):continue
                    for b in (0,1):
                        for u in range(64):
                            if all(c[b^((u&y).bit_count()&1)] for y,c in enumerate(valid)):
                                print(r,k,w,*E,*S,b,u)
