"""Independent exact regression of supplied endpoint-role recognition."""
from fractions import Fraction as Q
from itertools import product
from random import Random

def recognize(rectangles):
    """Each (rectangle, u, v, left-role, right-role, exact-cost) is one edge."""
    def columns(R,u,v,r,t):return ((0,u,r),(0,v,t),(1,R,0))
    variables=sorted({a for R,u,v,r,t,w in rectangles for a in columns(R,u,v,r,t)})
    index={a:i for i,a in enumerate(variables)}
    m=len(variables)
    A=[]
    for R,u,v,r,t,w in rectangles:
        a=[Q(0)]*m+[Q(w)]
        for k in columns(R,u,v,r,t):a[index[k]]+=1
        A.append(a)
    piv=[]
    for j in range(m):
        k=next((k for k in range(len(piv),len(A)) if A[k][j]),None)
        if k is None:continue
        i=len(piv); A[i],A[k]=A[k],A[i]
        d=A[i][j]
        A[i]=[x/d for x in A[i]]
        for k in range(len(A)):
            if k!=i and A[k][j]:
                d=A[k][j]
                A[k]=[x-d*y for x,y in zip(A[k],A[i])]
        piv.append(j)
    if any(all(not x for x in row[:-1]) and row[-1] for row in A):
        return None
    x=[Q(0)]*m
    for i,j in enumerate(piv):x[j]=A[i][-1]
    sol=dict(zip(variables,x))
    assert all(sum(sol[key] for key in columns(R,u,v,r,t))==w for R,u,v,r,t,w in rectangles)
    return sol

def run():
    rng=Random(272744)
    ok=bad=0
    for n in range(3,12):
        for rep in range(24):
            alpha={(v,t):Q(rng.randrange(-9,10)*(10**45 if rep==0 else 1),1+rng.randrange(23))
                   for v,t in product(range(n),range(3))}
            label={v:rng.randrange(3) for v in range(n)}
            edges=[]; ids=0
            def parse(V):
                nonlocal ids
                if len(V)<2:return
                s=rng.randrange(1,len(V)); a,b=V[:s],V[s:]
                for i,j in product(range(3),repeat=2):
                    if rng.randrange(4)==0:continue
                    I=[u for u in a if label[u]==i]
                    J=[v for v in b if label[v]==j]
                    if not I or not J:continue
                    l,r=rng.randrange(3),rng.randrange(3)
                    offset=Q(rng.randrange(-25,26),1+rng.randrange(17))
                    for u,v in product(I,J):edges.append((ids,u,v,l,r,alpha[u,l]+alpha[v,r]+offset))
                    ids+=1
                parse(a);parse(b)
            parse(list(range(n)))
            assert recognize(edges) is not None
            ok+=1
            # A complete four-cell witness: any single-entry change violates
            # its two-row/two-column alternating sum under the supplied roles.
            corruptible=next(((i,j,k,l) for i,(a,u,v,*_) in enumerate(edges)
                             for j,(b,x,w,*_) in enumerate(edges[:i]) if a==b and x!=u and w!=v
                             for k,(c,y,z,*_) in enumerate(edges) if a==c and y==u and z==w
                             for l,(d,y,z,*_) in enumerate(edges) if a==d and y==x and z==v),None)
            if corruptible is not None:
                broken=edges.copy(); i=corruptible[0]; a=broken[i]
                broken[i]=(*a[:-1],a[-1]+1)
                assert recognize(broken) is None
                bad+=1
    print(f"{ok} exact positive recognitions, {bad} deliberately corrupted rectangle recognitions")

if __name__=='__main__':run()
