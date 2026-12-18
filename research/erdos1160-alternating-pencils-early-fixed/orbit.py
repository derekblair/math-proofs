"""Ordered pairs of alternating forms over F2, simultaneous GL congruence."""
from itertools import combinations, product
from math import comb
from collections import deque

def census(N):
    I=[0]*(N+1)
    for d in range(1,N+1):
        count=2**d-sum(e*I[e] for e in range(1,d) if d%e==0)
        assert count%d==0
        I[d]=count//d
    T=[0]*(N+1)
    T[0]=1
    for w in range(1,N+1):
        if w%2:
            c=1
        else:
            u=w//2
            c=1+sum(I[d] for d in range(1,u+1) if u%d==0)
        T=[sum(T[k-i*w]*comb(c+i-1,i) for i in range(k//w+1)) for k in range(N+1)]
    return T

def brute(n):
    pairs=list(combinations(range(n),2))
    idx={p:i for i,p in enumerate(pairs)}
    d=len(pairs)
    mats=1<<d
    pm=[]
    for a,b in ((a,b) for a,b in product(range(n),repeat=2) if a!=b):
        # Elementary GL2 transvection in arbitrary n: new basis vector a is old a+b.
        changed=[]
        for m in range(mats):
            im=m
            for k in range(n):
                if k not in (a,b) and m>>idx[tuple(sorted((b,k)))]&1:
                    im ^= 1<<idx[tuple(sorted((a,k)))]
            changed.append(im)
        pm.append(changed)
    unseen=set(range(mats*mats))
    count=0
    while unseen:
        start=unseen.pop()
        todo=deque([start])
        count+=1
        while todo:
            m=todo.popleft()
            a,b=m>>d,m&(mats-1)
            for p in pm:
                new=(p[a]<<d)|p[b]
                if new in unseen:
                    unseen.remove(new)
                    todo.append(new)
    return count

if __name__=='__main__':
    A=census(30)
    for n in range(6): assert A[n]==brute(n),(n,A[n],brute(n))
    print('GENERATOR-ORBIT-BFS',[(n,A[n]) for n in range(6)])
    print('PENCIL-CLASSIFICATION-COEFFICIENTS',[(n,A[n]) for n in range(10,23)])
