from itertools import combinations
from fractions import Fraction as F
from random import Random
from collections import defaultdict
from decimal import Decimal as D, getcontext

def literal(n,ed):
    total=0; co=dict.fromkeys(ed,0)
    for a,b,c,d in combinations(range(n),4):
        for u,v,w,z in ((a,b,c,d),(a,b,d,c),(a,c,b,d)):
            E=[tuple(sorted(e)) for e in ((u,v),(v,w),(w,z),(z,u))]
            if not all(e in ed for e in E):continue
            from math import prod
            total+=prod(ed[e] for e in E)
            for i,e in enumerate(E):
                co[e]+=prod(ed[f] for j,f in enumerate(E) if j!=i)
    return total,co

def solver(n,ed,high,tiny,Dual=F):
    N=[[] for _ in range(n)]
    for u,v in ed:N[u].append(v);N[v].append(u)
    ww={e:Dual(x) for e,x in ed.items()}
    def w(i,j):return ww.get(tuple(sorted((i,j))),0)
    H={i for i in range(n) if len(N[i])>high}
    M={i for i in range(n) if tiny<len(N[i])<=high}
    L=set(range(n))-H-M;U=M|L
    def val(C,edges_sq=False):
        Z=defaultdict(F)
        for k in C:
            for i,j in combinations(sorted(N[k]),2):
                q=w(i,k)*w(k,j)
                Z[i,j]+=q*q if edges_sq else q
        return Z
    def dot(i,j,C,p=1):
        return sum(((w(i,k)*w(k,j))**p for k in C),F(0))
    T1=0;T2=0;T3=0;T4=0;T5=0
    ML=val(L); MM=val(M); Q=val(U,True)
    for i,j in combinations(sorted(H),2):
        S=dot(i,j,H);q=dot(i,j,H,2)
        T1+=(S*S-q)/4
        T3+=S*(ML[i,j]+MM[i,j])
    for i,j in list(Q):
        S=ML[i,j]+MM[i,j];z=(S*S-Q[i,j])/2
        T2+=z/2 if i in U and j in U else z
    for i in M:
        for j in H:
            e=tuple(sorted((i,j)))
            T4+=dot(i,j,H)*(ML[e]+MM[e]/2)
    for x,y in ed:
        if x not in L or y not in L:continue
        for r in N[x]:
            if r not in H:continue
            for s in N[y]:
                if s in H and r!=s:
                    T5+=w(x,y)*w(x,r)*w(y,s)*w(r,s)
    return [T1,T2,T3,T4,T5]

