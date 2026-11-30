from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import combinations,product
from random import Random
from lift import lifted,masked
from fast import multiply

def normal(A,n,changes):
    # Optional normalized replace/delete view; additive input is independent.
    S=dict(A); out=[]
    for u,v,w in changes:
        k=tuple(sorted((u,v)))
        if u==v:raise ValueError("loop")
        out.append((*k,w-S.get(k,0)))
        if w:S[k]=w
        else:S.pop(k,None)
    return out

def chunked(n,A,updates,b,s,threshold=2):
    state=[[0]*n for _ in range(n)]
    for (u,v),x in A.items():state[u][v]=state[v][u]=x
    out=[]; audit=Counter()
    for l in range(0,len(updates),b):
        E=updates[l:l+b]; U=lifted({},E,threshold,base=False)
        # Build local incident ranks BEFORE their respective global edit.
        h=[[] for _ in range(n)]; pos=[]
        for u,v,d in E:
            pos.append((len(h[u]),len(h[v])))
            h[u].append((v,d));h[v].append((u,d))
        rows=[]; bank={}
        for v,L in enumerate(h):
            if not L: continue
            buf=[0]*n
            for j,(w,d) in enumerate(L):
                if j and j%s==0:
                    bank[v,j]=len(rows);rows.append(buf.copy())
                buf[w]+=d
        audit['chunks']+=1; audit['rows']+=len(rows)
        assert len(rows)<=2*len(E)//s
        old=multiply(state,state)
        bulk=multiply(rows,state) if rows else []
        def mixed(v,q,k):
            j=k-k%s
            a=0 if j==0 else bulk[bank[v,j]][q]
            tail=h[v][j:k]
            assert len(tail)<s
            audit['tail terms']+=len(tail)
            return a+sum(d*state[u][q] for u,d in tail)
        for (u,v,d),(i,j),z in zip(E,pos,U):
            out.append(z+d*(old[u][v]+mixed(u,v,i)+mixed(v,u,j)))
        for u,v,d in E:
            state[u][v]+=d;state[v][u]+=d
    return out,audit

