import random
from collections import Counter
from itertools import combinations

def walsh(a):
    a=a[:]; s=1
    while s<len(a):
        for i in range(0,len(a),2*s):
            for j in range(i,i+s):
                x,y=a[j],a[j+s]
                a[j],a[j+s]=x+y,x-y
        s*=2
    return a

def dense(freq,q):
    return [freq.get(i,0) for i in range(q)]
def dot(x,y):return (x&y).bit_count()&1

def chart(rows,r):
    p=[]; p_inv={0:0}; b=[0]*r; a=[]
    m=r; F=[r]
    for R in rows:
        code=p_inv[sum((j in R)<<i for i,j in enumerate(p))]
        if all(dot(code,b[j]) for j in R) and m-F[code]==2*len(R):
            a.append(code)
            continue
        j=next(j for j in range(r) if dot(code,b[j])!=(j in R))
        d=len(p); p.append(j)
        for y in R:b[y]|=1<<d
        # Direct rebuilding of inverse pivots over all tags (not all rows).
        p_inv={sum(dot(x,b[y])<<i for i,y in enumerate(p)):x for x in range(1<<(d+1))}
        assert len(p_inv)==1<<(d+1)
        F=walsh(dense(Counter(b),1<<(d+1)))
        a.append(1<<d)
    return a,b,len(p)

def cut_terms(X,Y,a,b,d):
    q=1<<d
    da,db=Counter(a),Counter(b)
    def split3(G,c,other):
        v=0
        for row in G:
            ft=walsh(dense(Counter(c[i] for i in row),q))
            v+=sum(n*((len(row)-ft[j])//2)**2 for j,n in other.items())
        return v
    L,R=split3(X,a,db),split3(Y,b,da)
    def grouped(G,c):
        H={}
        for i,row in enumerate(G):
            for k in row:
                H.setdefault(c[i],Counter())[c[k]]+=1
        return {x:(sum(hist.values()),walsh(dense(hist,q))) for x,hist in H.items()}
    U,V=grouped(X,a),grouped(Y,b)
    cross=sum(((d1-f1[y])//2)*((d2-f2[x])//2)
              for x,(d1,f1) in U.items() for y,(d2,f2) in V.items())
    brute_cross=sum(dot(a[k],b[j])*dot(a[i],b[ell])
                    for i,row_x in enumerate(X) for k in row_x
                    for j,row_y in enumerate(Y) for ell in row_y)
    assert cross==brute_cross
    T=walsh(dense(db,q))
    alt=sum(c1*c2*((len(b)-T[x]-T[y]+T[x^y])//4)**2
            for x,c1 in da.items() for y,c2 in da.items())
    return L,R,cross,alt

def trace(G):
    if len(G)<=1:return 0
    l=len(G)//2
    X=[{j for j in row if j<l} for row in G[:l]]
    Y=[{j-l for j in row if j>=l} for row in G[l:]]
    B=[{j-l for j in row if j>=l} for row in G[:l]]
    a,b,d=chart(B,len(Y))
    assert all(dot(x,y)==(j in B[i]) for i,x in enumerate(a) for j,y in enumerate(b))
    l,r,c,v=cut_terms(X,Y,a,b,d)
    return trace(X)+trace(Y)+4*(l+r+c)+2*v

def brute(G):
    terms=[0,0]
    for a,b,c,d in combinations(range(len(G)),4):
        terms[0]+=int(b in G[a] and c in G[b] and d in G[c] and a in G[d])
        terms[0]+=int(b in G[a] and d in G[b] and c in G[d] and a in G[c])
        terms[0]+=int(c in G[a] and b in G[c] and d in G[b] and a in G[d])
    return terms[0]
