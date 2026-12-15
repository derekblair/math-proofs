"""Exact reference for chronological counts. The fast backend pads to integer Strassen."""
from collections import Counter,defaultdict
from itertools import combinations,product
from random import Random
from fractions import Fraction as F
import fast

def masked(X,Y,Q,D=2):
    left=Counter(u for u,v in Q); right=Counter(v for u,v in Q)
    ans={q:0 for q in Q}; high=set()
    for u,v in Q:
        a,b=X.get(u,{}),Y.get(v,{})
        if left[u]>D and right[v]>D:
            high.add((u,v))
        else:
            if left[u]>D or right[v]<=D and len(a)>len(b): a,b=b,a
            ans[u,v]=sum(x*b.get(w,0) for w,x in a.items())
    U=sorted({u for u,v in high}); V=sorted({v for u,v in high})
    li=defaultdict(dict); ri=defaultdict(dict)
    for u in U:
        for w,x in X.get(u,{}).items(): li[w][u]=x
    for v in V:
        for w,y in Y.get(v,{}).items(): ri[w][v]=y
    K=[]
    for w in li.keys()&ri.keys():
        a,b=li[w],ri[w]
        if len(a)+len(b)>D:
            K.append(w)
        else:
            for (u,x),(v,y) in product(a.items(),b.items()):
                if (u,v) in high:ans[u,v]+=x*y
    if K:
        M=fast.multiply([[li[w].get(u,0) for w in K] for u in U],
                        [[ri[w].get(v,0) for v in V] for w in K])
        for i,u in enumerate(U):
            for j,v in enumerate(V):
                if (u,v) in high:ans[u,v]+=M[i][j]
    return ans

def dyadic(i):
    z=0
    for k in reversed(range(i.bit_length())):
        if i>>k&1:
            B=1<<k
            yield z,B
            z+=B
    assert z==i

def aggregate(X,row,w,x): 
    X[row][w]=X[row].get(w,0)+x

def lifted(A,updates,D=2,base=True):
    t=len(updates); X=defaultdict(dict)
    if base:
        for (u,v),x in A.items():
            aggregate(X,(u,-1,1),v,x); aggregate(X,(v,-1,1),u,x)
    for i,(u,v,x) in enumerate(updates):
        for k in range(t.bit_length()):
            B=1<<k; I=i-i%B
            aggregate(X,(u,I,B),v,x); aggregate(X,(v,I,B),u,x)
    plan=[]
    for i,(u,v,x) in enumerate(updates):
        terms=list(dyadic(i))+([(-1,1)] if base else [])
        plan.append([((u,I,B),(v,J,C)) for (I,B),(J,C) in product(terms,repeat=2)])
    Q={q for row in plan for q in row}
    res=masked(X,X,Q,D)
    return [x*sum(res[q] for q in terms) for (_,_,x),terms in zip(updates,plan)]

