from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import isqrt, prod
import random

ROLES=range(5)
PAIRS=list(combinations(ROLES,2))
key=lambda u,v: tuple(sorted((u,v)))

class Graph:
    def __init__(self, role, edge, unary):
        self.role=role
        self.v=list(role)
        self.edge=edge
        self.unary=unary
        self.parts=[[x for x in self.v if role[x]==i] for i in ROLES]
        self.nbr={x:set() for x in self.v}
        for u,v in edge:
            assert self.role[u]!=self.role[v]
            self.nbr[u].add(v)
            self.nbr[v].add(u)
    def w(self,u,v):
        return self.edge.get(key(u,v),0)

def direct(G):
    return sum(prod(G.w(u,v) for u,v in combinations(A,2))*prod(G.unary[v] for v in A)
               for A in product(*G.parts))

def grouped(G, axes, unary, blocked=None):
    if any(not axis for axis in axes): return 0
    weight=lambda A: prod(unary[v] for v in A)*prod(G.w(u,v) for u,v in combinations(A,2))
    cross=lambda A,B: prod(G.w(u,v) for u in A for v in B)
    X,Y,Z=axes
    wx,wy,wz=[[weight(A) for A in axis] for axis in axes]
    L=[[wx[i]*cross(A,B) for B in Y] for i,A in enumerate(X)]
    R=[[wy[j]*cross(B,C) for C in Z] for j,B in enumerate(Y)]
    Q=[[wz[k]*cross(A,C) for k,C in enumerate(Z)] for A in X]
    P=[[sum(L[i][j]*R[j][k] for j in range(len(Y))) for k in range(len(Z))]
       for i in range(len(X))]
    return sum(P[i][k]*Q[i][k] for i in range(len(X)) for k in range(len(Z)))

def recognized(G, dense, sparse, core):
    m=len(G.edge)
    live=set(G.v)
    deg={v:Counter(G.role[u] for u in G.nbr[v]) for v in G.v}
    # Checker independently generates exactly the sets that a degeneracy listing returns.
    incident=defaultdict(list)
    tally={v:Counter() for v in G.v}
    for u,v,w in combinations(G.v,3):
        if key(u,v) in G.edge and key(u,w) in G.edge and key(v,w) in G.edge:
            for a,b,c in ((u,v,w),(v,u,w),(w,u,v)):
                incident[a].append((b,c))
                tally[a][key(G.role[b],G.role[c])]+=1
    def recount():
        for v in live:
            neigh=G.nbr[v]&live
            assert deg[v]==Counter(G.role[u] for u in neigh)
            C=Counter(key(G.role[u],G.role[w]) for u,w in combinations(neigh,2) if key(u,w) in G.edge)
            assert tally[v]==C
    def classify(v):
        p=max(deg[v].values(),default=0)
        r,i,j=min((tally[v][i,j],i,j) for i,j in PAIRS if G.role[v] not in (i,j))
        if r==0: return 'zero',i,j
        if dense(m,p): return 'dense',i,j
        if sparse(m,p) and r*r<=p*p*p: return 'sparse',i,j
        return None
    stats=Counter()
    out=0
    charge=0
    while True:
        recount()
        choice=next(((v,c) for v in sorted(live) if (c:=classify(v)) is not None),None)
        if not choice: break
        v,(kind,i,j)=choice
        stats[kind]+=1
        if kind!='zero':
            E=[(b,c) for b,c in incident[v] if b in live and c in live and key(G.role[b],G.role[c])==(i,j)]
            assert len(E)==tally[v][i,j]
            N=[[(u,) for u in G.parts[t] if u in live and u in G.nbr[v]] for t in ROLES if t not in (i,j,G.role[v])]
            unary={u:G.unary[u]*G.w(u,v) for u in G.nbr[v]&live}
            out+=G.unary[v]*grouped(G,[E,*N],unary)
        charge+=max(deg[v].values(),default=0)
        live.remove(v)
        for u in G.nbr[v]&live: deg[u][G.role[v]]-=1
        for a,b in incident[v]:
            if a in live and b in live:
                tally[a][key(G.role[v],G.role[b])]-=1
                tally[b][key(G.role[v],G.role[a])]-=1
    assert charge<=m
    H=defaultdict(list)
    for u,v in G.edge:
        if u in live and v in live: H[key(G.role[u],G.role[v])].append((u,v))
    if any(not live.intersection(P) for P in G.parts):
        stats['empty']+=1
        return out,stats
    e,i,j=min((len(H[i,j]),i,j) for i,j in PAIRS)
    if not core(m,e):
        stats['reject']+=1
        # Check an exact fallback on just the remaining labels, with prior pin contributions.
        return out+direct(Graph({v:G.role[v] for v in live},{e:w for e,w in G.edge.items() if set(e)<=live},G.unary)),stats
    k,l=next((k,l) for k,l in PAIRS if i not in (k,l) and j not in (k,l))
    s,=set(ROLES)-{i,j,k,l}
    stats['core']+=1
    return out+grouped(G,[H[i,j],H[k,l],[(v,) for v in G.parts[s] if v in live]],G.unary),stats

def fixture(L, signed=True):
    role={}
    edge={}
    unary={}
    for q,d in enumerate(((0,1),(2,3))):
        v={(i,b,z):(i,0,0,0) if b==0 and z==0 else (i,q+1,b,z)
           for i in ROLES for b in range(2) for z in range(L)}
        role.update({u:i for (i,b,z),u in v.items()})
        unary.update({u:1+((i+b+z)%3)-1 for (i,b,z),u in v.items()})
        for i,j in PAIRS:
            for b,c,z,t in product(range(2),range(2),range(L),range(L)):
                if ((b!=c or z==t) if (i,j)==d else b==c):
                    edge[key(v[i,b,z],v[j,c,t])]=(1+(z==t)) if not signed else ((3*z+5*t+i-j+q)%7)-3
    return Graph(role,edge,unary)

def main():
    F=Fraction
    W=lambda a,b,c: a+b if c*(a+b)<=a*b else (a*b+a*c+b*c)**2/(4*a*b*c)
    assert W(F(2),F(1),F(1))==F(25,8)
    assert W(F(3,2),F(1),F(1))==F(8,3)
    assert W(F(1),F(19,20),F(11,20))==F(654481,334400)<F(19572,10000)
    assert 1+F(9,20)*(F(25,8)-1)==F(313,160)<F(19572,10000)
    assert 1+F(573,1000)*(F(8,3)-1)==F(391,200)<F(19572,10000)
    R=random.Random(8675309)
    stats=Counter()
    count=0
    settings=[
        (lambda m,p:p**20<=m**9,lambda m,p:p**1000<=m**573,lambda m,e:e**20<=m**19),
        (lambda m,p:False,lambda m,p:True,lambda m,e:True),
        (lambda m,p:False,lambda m,p:False,lambda m,e:True),
        (lambda m,p:False,lambda m,p:False,lambda m,e:False),
    ]
    for a in range(170):
        role={}
        for i in ROLES:
            for j in range(R.randint(1,4)): role[len(role)]=i
        E={key(u,v):R.randrange(-3,4) for u,v in combinations(role,2)
           if role[u]!=role[v] and R.randrange(10)<(a%9)+1}
        U={u:R.randrange(-3,4) for u in role}
        G=Graph(role,E,U)
        expected=direct(G)
        for settings_i in settings:
            val,st=recognized(G,*settings_i)
            assert val==expected
            stats.update(st);count+=1
        # Tagged result also works in small characteristic; no division by permutation factors.
        for p in (2,3,5,7):
            H=Graph(role,{e:w%p for e,w in E.items()},{u:w%p for u,w in U.items()})
            val,_=recognized(H,*settings[a%4]); assert val%p==expected%p
            count+=1
    for L in (2,3,4):
        G=fixture(L)
        for v in G.v:
            by=[{u for u in G.nbr[v] if G.role[u]==i} for i in ROLES]
            assert min(len(by[i]) for i in ROLES if i!=G.role[v])>=L
            if v[1]!=0:
                assert min(sum(key(a,b) in G.edge for a in by[i] for b in by[j])
                           for i,j in PAIRS if G.role[v] not in (i,j))<=L+1
        expected=direct(G)
        for settings_i in settings:
            val,st=recognized(G,*settings_i)
            assert val==expected
            count+=1; stats.update(st)
    assert all(stats[c]>0 for c in ('zero','dense','sparse','empty','core','reject'))
    print(f"{count} exact comparisons; counters independently reconstructed after each deletion")
    print('dispatch totals: '+', '.join(f'{k}={v}' for k,v in sorted(stats.items())))
    print('rational bounds: balanced=313/160; sparse=391/200; core=654481/334400 < 1.9572')

if __name__=='__main__':main()
