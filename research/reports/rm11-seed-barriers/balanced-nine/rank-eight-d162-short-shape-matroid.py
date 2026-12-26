from collections import defaultdict, Counter
from itertools import permutations, product
from functools import lru_cache
import sys
P=(0,1,2,4,8,16,32,64)
def classes(E):
    d=defaultdict(list)
    for i in range(len(P)+len(E)):
        d[sum((i==8+j or i==0 and not x.bit_count()%2 or 1<=i<8 and x>>(i-1)&1)<<j for j,x in enumerate(E))].append(i)
    return d
@lru_cache(None)
def G(d):
    def extend(L,B):
        if len(B)==d:
            yield tuple(L);return
        for x in range(1,1<<d):
            if x not in L:yield from extend(L+[x^y for y in L],[*B,x])
    return list(extend([0],[]))
def sym(E,S,F=None,T=None):
    if F is None:F=E
    if T is None:T=S
    A,B=classes(E),classes(F)
    Y=P+tuple(F)
    src=(1,)*8+tuple(S)
    dst=(1,)*8+tuple(T)
    for L in G(len(E)):
        if any(len(B.get(L[a],[]))!=len(v) for a,v in A.items()):continue
        order=sorted(A)
        for choice in product(*(permutations(B[L[a]]) for a in order)):
            p=[-1]*len(Y)
            for v,js in zip(order,choice):
                for i,j in zip(A[v],js):p[i]=j
            t=Y[p[0]]
            axes=[Y[p[i]]^t for i in range(1,8)]
            ds=src[0]*dst[p[0]]
            dslope=sum((src[i]*dst[p[i]]!=ds)<<(i-1) for i in range(1,8))
            for i,x in enumerate(E,8):
                if src[i]*dst[p[i]]!=ds*(1-2*((x&dslope).bit_count()&1)):break
            else:
                X=tuple(sum(((x&a).bit_count()%2)<<i for i,a in enumerate(axes))^dslope for x in range(128))
                yield X
if __name__=='__main__':
    E=tuple(map(int,sys.argv[1:5]))
    F=tuple(map(int,sys.argv[5:9])) if len(sys.argv)>5 else E
    S=(1,)*4
    A=set(sym(E,S,F,S))
    print('distinct spatial maps',len(A),file=sys.stderr)
    for x in sorted(A):print(*x)
