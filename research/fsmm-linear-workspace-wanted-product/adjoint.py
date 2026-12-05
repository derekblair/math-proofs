"""Literal check of the support-aware matrix product and its streamed adjoint."""
from collections import defaultdict
from fractions import Fraction as F
from random import Random

def recover(A,B,G,n,k,z):
    # B's stored keys are the structural inputs, including numerical zeros.
    S={(i,j) for i,w in A for v,j in B if w==v}
    byrow=defaultdict(set)
    for i,j in S:byrow[i].add(j)
    C={}; deriv={e:0 for e in B}
    for level in range(z.bit_length()+1):
        rowset={i for i in byrow if len(byrow[i]).bit_length()==level+1}
        live={(i,j) for i,j in S if i in rowset}
        if not live:continue
        K=1<<(level+2); r=defaultdict(list)
        for i,j in live:r[j].append(i)
        while live:
            h=[];active=defaultdict(int); full=defaultdict(int)
            for j in range(z):
                def cost(b):
                    return sum(full[i,b] for i in r[j] if (i,j) in live)+sum(active[i,b] for i in rowset if j in byrow[i])
                b=min(range(K),key=cost);h.append(b)
                for i in rowset:
                    if j in byrow[i]:
                        full[i,b]+=1;active[i,b]+=int((i,j) in live)
            found={(i,j) for i,j in live if full[i,h[j]]==1}
            assert len(found)*2>=len(live)>0
            Cstar=defaultdict(int)
            for (i,j) in found:
                Cstar[i,h[j]]+=G.get((i,j),0)
            Bhash=defaultdict(int)
            for (i,j),b in B.items():Bhash[i,h[j]]+=b
            for i,j in found:
                C[i,j]=sum(A.get((i,v),0)*Bhash[v,h[j]] for v in range(k))
            for v,j in B:
                deriv[v,j]+=sum(A.get((i,v),0)*Cstar[i,h[j]] for i in rowset)
            live-=found
    return C,deriv

r=Random(878)
for u in range(300):
    n,k,z=[r.randrange(1,11) for j in range(3)]
    A={(i,j):F(r.randrange(-7,8),3) for i in range(n) for j in range(k) if r.randrange(3)}
    B={(i,j):F(r.randrange(-3,4),5) for i in range(k) for j in range(z) if r.randrange(3)}
    G={(i,j):F(r.randrange(-4,5),11) for i in range(n) for j in range(z) if r.randrange(3)}
    C,T=recover(A,B,G,n,k,z)
    assert all(C.get((i,j),0)==sum(A.get((i,v),0)*B.get((v,j),0) for v in range(k)) for i in range(n) for j in range(z))
    assert all(T[v,j]==sum(A.get((i,v),0)*G.get((i,j),0) for i in range(n)) for v,j in B)
    assert sum(x*G.get(e,0) for e,x in C.items())==sum(x*T[e] for e,x in B.items())
print('300 inhomogeneous signed supports: forward recovery, streamed transpose, adjoint identity')
