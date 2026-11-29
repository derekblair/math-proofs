from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from sys import argv

def edges(c):
    return zip(c, c[1:] + c[:1])

def oriented(i, j):
    return ((i, j), 1) if i < j else ((j, i), -1)

def vector(c):
    a=Counter()
    for i,j in edges(c):
        e,s=oriented(i,j)
        a[e]+=s
    return a

def build(m):
    assert m>=1
    n=4
    A=(0,1,2,3)
    C=[A]
    T=None
    for _ in range(m):
        h,a,b,c=A
        u=n
        n+=1
        if T is not None:
            old=set(e for w in C+[T] for e in vector(w))
            assert oriented(h,b)[0] not in old
        C.extend([(h,b,c,u,a),(h,c,u,a,b)])
        T=(a,b,c,u)
        A=T
    C.append(T[::-1])
    assert n==m+4 and len(C)==2*m+2
    return n,C

def nullity(cycles):
    V=[vector(c) for c in cycles]
    E=sorted(set().union(*V))
    n=len(V)
    a=[[F(v[e]) for v in V] for e in E]
    r=0
    for j in range(n):
        f=next((i for i in range(r,len(a)) if a[i][j]),None)
        if f is None:
            continue
        a[r],a[f]=a[f],a[r]
        u=a[r][j]
        a[r]=[x/u for x in a[r]]
        for i in range(r+1,len(a)):
            if a[i][j]:
                u=a[i][j]
                a[i]=[x-u*y for x,y in zip(a[i],a[r])]
        r+=1
    return n-r

def inflate(n,cycles,length):
    E={}
    for C in cycles:
        for e in vector(C):
            if e not in E:
                E[e]=list(range(n,n+length-1))
                n+=length-1
    C=[tuple(p for u,v in edges(c)
             for p in [u,*((E[(u,v)]) if u<v else reversed(E[(v,u)]))])
       for c in cycles]
    assert all(len(set(c))==len(c) for c in C)
    return n,C

def returns(n,C):
    S=[dict(edges(c)) for c in C]
    for start in range(n):
        W=[(start,)]
        for T in S:
            W=W+[p+(T[p[-1]],) for p in W if p[-1] in T]
        for p in W:
            if len(p)>1 and p[0]==p[-1]:
                yield p

def certify(C,W):
    pos=defaultdict(list)
    neg=defaultdict(list)
    for t,(c,w) in enumerate(zip(C,W)):
        for i,j in edges(c):
            e,s=oriented(i,j)
            (pos if s>0 else neg)[e].append([t,w])
    count=0
    for e in pos.keys()|neg.keys():
        L,R=pos[e],neg[e]
        while L and R:
            t,a=L[-1]
            s,b=R[-1]
            assert t!=s
            q=min(a,b)
            count+=q
            L[-1][1]-=q
            R[-1][1]-=q
            if L[-1][1]==0:L.pop()
            if R[-1][1]==0:R.pop()
        assert not L and not R
    return count

def smallest():
    C=[(0,1,2,3),(0,3,1,2),(0,2,3,1),(1,3,2)]
    R=Counter()
    for P in returns(4,C):
        R[len(P)-1]+=1
        A=Counter()
        for i,j in zip(P,P[1:]):
            e,s=oriented(i,j)
            A[e]+=s
        assert not any(A.values())
    assert R[4]==2 and R[3]==0
    assert nullity(C)==1
    assert certify(C,[1,1,1,2])>0
    print('four vertices, four layers, ray (1,1,1,2), return length counts:',sorted(R.items()))

def check(m):
    n,C=build(m)
    w=[1]+[2**i for i in range(m) for _ in range(2)]+[2**m]
    assert nullity(C)==1
    n2,C2=inflate(n,C,m+1)
    assert n2==3*m*m+5*m+4 and len(C2)==2*m+2
    pairs=certify(C2,w)
    print(f'm={m}, labels={n2}, layers={len(C2)}, terminal multiplicity={w[-1]}, two-return pairs={pairs}')

if __name__=='__main__':
    smallest()
    for m in map(int,argv[1:] or ('1','2','3','4','8','16','32')):
        check(m)
