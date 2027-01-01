"""Small exact reference for the simultaneous-shared-variable contraction."""
from itertools import product
from math import prod

calls=[0]
def add(A,B,p,s=1):
    return [[(a+s*b)%p for a,b in zip(x,y)] for x,y in zip(A,B)]
def strassen(A,B,p):
    n=len(A)
    if n==1:return [[A[0][0]*B[0][0]%p]]
    q=n//2
    def quad(T):
        return ([v[:q] for v in T[:q]],[v[q:] for v in T[:q]],
                [v[:q] for v in T[q:]],[v[q:] for v in T[q:]])
    a,b,c,d=quad(A);e,f,g,h=quad(B)
    m1=strassen(add(a,d,p),add(e,h,p),p)
    m2=strassen(add(c,d,p),e,p)
    m3=strassen(a,add(f,h,p,-1),p)
    m4=strassen(d,add(g,e,p,-1),p)
    m5=strassen(add(a,b,p),h,p)
    m6=strassen(add(c,a,p,-1),add(e,f,p),p)
    m7=strassen(add(b,d,p,-1),add(g,h,p),p)
    tl=add(add(add(m1,m4,p),m5,p,-1),m7,p)
    tr=add(m3,m5,p)
    bl=add(m2,m4,p)
    br=add(add(add(m1,m2,p,-1),m3,p),m6,p)
    return [x+y for x,y in zip(tl,tr)]+[x+y for x,y in zip(bl,br)]

def blocked(A,B,h,p):
    n=len(A);k=len(B);m=len(B[0])
    C=[[0]*m for _ in range(n)]
    for u in range(0,n,h):
        for v in range(0,m,h):
            for t in range(0,k,h):
                X=[[A[i][j] if i<n and j<k else 0 for j in range(t,t+h)] for i in range(u,u+h)]
                Y=[[B[i][j] if i<k and j<m else 0 for j in range(v,v+h)] for i in range(t,t+h)]
                D=strassen(X,Y,p)
                for i in range(min(h,n-u)):
                    for j in range(min(h,m-v)):
                        C[u+i][v+j]=(C[u+i][v+j]+D[i][j])%p
    return C

def contract(F,x,B,D,p,optimized):
    if len(F)==2 and optimized:
        S0,S1=(set(t) for t,_ in F)
        shared=tuple(sorted(S0&S1))
        assert x in shared and set(shared)<=B
        left,right=tuple(sorted(S0-S1)),tuple(sorted(S1-S0))
        union=sorted(S0|S1)
        if len(union)==5 and left and right and all(len(D[j]) for j in union):
            calls[0]+=1
            L,Q,R=(list(product(*(D[j] for j in W))) for W in (left,shared,right))
            def table(s,M,z,x,Z,X):
                return [[M.get(tuple(v[i] for i in s),0)
                        for q in X for v in [{**dict(zip(z,c)),**dict(zip(x,q))}]]
                       for c in Z]
            A=table(*F[0],left,shared,L,Q)
            B0=table(*F[1],shared,right,Q,R)
            h=1<<(max(len(D[j]) for j in union)-1).bit_length()
            C=blocked(A,B0,h,p)
            return left+right,{u+v:C[i][j] for i,u in enumerate(L) for j,v in enumerate(R)},set(shared)
    else:
        shared=(x,)
    S=tuple(sorted(set().union(*(set(s) for s,_ in F))-set(shared)))
    R={}
    for w in product(*(D[j] for j in S)):
        W=dict(zip(S,w));z=0
        for t in product(*(D[j] for j in shared)):
            W.update(zip(shared,t));z+=prod(t.get(tuple(W[j] for j in s),0) for s,t in F)
        R[w]=z%p
    return S,R,set(shared)
