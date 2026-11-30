"""Literal actual core, expanded selected cherries, rank lift and min-cut oracle."""
from collections import defaultdict,Counter
from itertools import combinations,permutations
from port_gate import owner_plan

def junction_path():
    I=list(range(10,18));E=list(zip(I,I[1:]));t=0
    for v in I:
        for _ in range(2 if v in (10,17) else 1):
            E.append((v,t));t+=1
    assert t==10 and len(E)==17
    return E

def junction_star():
    E=[(10,11),(10,12),(10,13),(11,14),(12,15),(13,16),(16,17)]
    t=0
    for v in range(10,18):
        for _ in range(3-sum(v in e for e in E)):
            E.append((v,t));t+=1
    assert t==10 and len(E)==17
    return E

def marks(special):
    P=[e for e in combinations(range(1,6),2) if special is None or e!=(1,2)]
    ids=[u for u in range(10) if u!=special]
    D=dict(zip(ids,P))
    if special is not None:D[special]=(0,5)
    return D

def make(E,W,tagmarks,aux=False):
    adj=defaultdict(list);leaves={};paths=[];ordinary_leaf={}
    last=18
    def edge(a,b):adj[a].append(b);adj[b].append(a)
    for j,(a,b) in enumerate(E):
        X=[a]
        if not (aux and W[j] and all(x==0 for x in W[j])):
            for k,r in enumerate(W[j]):
                X.append(last);last+=1
                edge(X[-1],last);ordinary_leaf[j,k]=last;leaves[last]=r;last+=1
        X.append(b)
        paths.append(X)
        for u,v in zip(X,X[1:]):edge(u,v)
    tag_leaf={}
    if not aux:
        for u,(a,b) in tagmarks.items():
            edge(u,last);edge(u,last+1)
            leaves[last]=a;leaves[last+1]=b;tag_leaf[u]=(last,last+1)
            last+=2
    return adj,leaves,paths,ordinary_leaf,tag_leaf

def edge(u,v):return min(u,v),max(u,v)

def aux_colour(A,ordtags):
    adj,leaf,*_=A
    col={}
    def succeeds():
        V={0}
        for u,(a,b) in ordtags.items():
            h=col[edge(u,adj[u][0])]
            q=((h<<(2*(a-1)))^(h<<(2*(b-1))))&255
            V.update(q^z for z in tuple(V))
        return len(V)==256
    def visit(L):
        if not L:return succeeds()
        (u,v,h),*r=L
        if u<10 or u in leaf:return visit(r)
        a,b=(i for i in adj[u] if i!=v)
        for x in (1,2,3):
            if x==h:continue
            col[edge(u,a)]=x;col[edge(u,b)]=x^h
            if visit([(a,u,x),(b,u,x^h),*r]):return True
        return False
    for H in permutations((1,2,3)):
        for w,h in zip(adj[10],H):col[edge(w,10)]=h
        if visit([(w,10,h) for w,h in zip(adj[10],H)]):return col.copy()
    raise AssertionError('independent exact rank oracle gave no palette')

def mincuts(B):
    adj,leaf,*_=B
    def solve(u,p,mask):
        if u in leaf:return (0,999) if not (mask>>leaf[u]&1) else (999,0)
        child=[solve(v,u,mask) for v in adj[u] if v!=p]
        return tuple(sum(min(L[s],1+L[1-s]) for L in child) for s in (0,1))
    return [min(solve(10,-1,m)) for m in range(1,32)]

def demo(W,special,expect,star=False):
    E=junction_star() if star else junction_path();D=marks(special)
    B=make(E,W,D)
    mins=mincuts(B)
    assert min(mins)>=4
    G=[i for i,v in enumerate(W) if v and not any(v)]
    ps=next((i for i,(u,v) in enumerate(E) if special in (u,v)),None)
    if ps is not None:G.append(ps)
    orig=G.copy()
    X=[E[i] for i in G]
    needed={k for k,i in enumerate(G) if len(W[i])==1 or i==ps}
    local=owner_plan(X,needed)
    assert (local is not None)==expect
    if not expect:
        print('robust internal pure-rare matching control not solved by the port gate',len(B[0]))
        return
    plan={G[k]:v for k,v in local.items()}
    if star:assert 3 in Counter(plan.values()).values()
    A=make(E,W,D,aux=True)
    O={k:p for k,p in D.items() if k!=special}
    C=aux_colour(A,O)
    output={}
    Dpre={};Dpost={}
    for i,(a,b) in enumerate(E):
        Y=A[2][i]
        Dpre[i,a]=C[edge(Y[0],Y[1])];Dpre[i,b]=C[edge(Y[-2],Y[-1])]
    Dpost.update(Dpre)
    for v in set(plan.values()):
        L=[i for i in G if plan.get(i)==v]
        assert len(L) in (2,3)
        for j,i in enumerate(L):Dpost[i,v]=Dpre[L[(j+1)%len(L)],v]
    adj,leaf,paths,out,tag_leaf=B
    for i,(a,b) in enumerate(E):
        X=paths[i]
        if i==ps:
            assert len(X)==2
            h=Dpost[i,a] if b==special else Dpost[i,b]
            output[edge(a,b)]=h
            continue
        if i in orig:
            if len(W[i])==1:K=[Dpost[i,a],Dpost[i,b]]
            else:
                assert len(W[i])==2
                K=[Dpost[i,a],next(q for q in (1,2,3) if q not in (Dpost[i,a],Dpost[i,b])),Dpost[i,b]]
            assert all(u!=v for u,v in zip(K,K[1:]))
            for j,h in enumerate(K):output[edge(X[j],X[j+1])]=h
            for j in range(len(W[i])):output[edge(X[j+1],out[i,j])]=K[j]^K[j+1]
        else:
            Y=A[2][i]
            for j in range(len(X)-1):output[edge(X[j],X[j+1])]=C[edge(Y[j],Y[j+1])]
            for j in range(len(W[i])):output[edge(X[j+1],out[i,j])]=C[edge(Y[j+1],A[3][i,j])]
    for t,p in D.items():
        h=output[edge(t,adj[t][0])]
        a,b=tag_leaf[t]
        if t==special:
            v=E[ps][0]
            h0=Dpre[ps,v];x=h0^h
            assert x and x!=h
        else:x=next(q for q in (1,2,3) if q!=h)
        output[edge(t,a)]=x;output[edge(t,b)]=x^h
    z=0
    for u,v in leaf.items():z^=output[edge(u,adj[u][0])]<<(2*v)
    cols=[]
    for t,(a,b) in O.items():
        h=output[edge(t,adj[t][0])]
        cols.append((t,h,(h<<(2*a))^(h<<(2*b))))
    opts={0:0}
    for i,(t,h,c) in enumerate(cols):
        opts.update({q^c:w|(1<<i) for q,w in list(opts.items())})
    assert z in opts
    for i,(t,h,c) in enumerate(cols):
        if opts[z]>>i&1:
            for v in tag_leaf[t]:output[edge(t,v)]^=h
    L=[0]*6
    for u,v in leaf.items():L[v]^=output[edge(u,adj[u][0])]
    assert L==[0]*6 and all(sorted(output[edge(u,v)] for v in adj[u])==[1,2,3] for u in adj if u not in leaf)
    print('independent exact restored physical 4-flow',len(adj),'vertices, min marked cut',min(mins),
          'degree-one',special is not None)

if __name__=='__main__':
    A=[[] for _ in range(17)]
    for j in (0,1,2,3):A[j]=[0]
    A[5]=[0,0]
    demo(A,None,True)
    B=[[] for _ in range(17)]
    for j in (0,1,2):B[j]=[0]
    B[15]=[1];B[16]=[2]
    demo(B,0,True)
    C=[[] for _ in range(17)]
    for j in (0,2,4,6):C[j]=[0]
    demo(C,None,False)

    S=[[] for _ in range(17)]
    for j in (0,1,2):S[j]=[0]
    S[6]=[0,0]
    demo(S,None,True,star=True)
