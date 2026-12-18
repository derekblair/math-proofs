"""Deterministic exact rainbow degree-profile count, for fixed positive demand bound."""
from itertools import product
from math import isqrt,lcm,prod

def functional(d):
    if d%2:
        r=(d+1)//2
        nodes=[i for i in range(-r,r+1) if i]
    else:
        r=d//2
        nodes=list(range(-r,r+1))
    div=[prod(x-y for y in nodes if y!=x) for x in nodes]
    den=lcm(*map(abs,div))
    return tuple((x,den//q) for x,q in zip(nodes,div)),den

def assignments(A):
    for xx in product(*A):
        yield tuple(x for x,w in xx),prod(w for x,w in xx)

def prepare(R,b,n):
    pack=[];used=set()
    for E in R:
        H=[];L=[];B=[];seen=set()
        for e in E:
            x,y=sorted(e)
            assert 0<=x<y<n and x not in seen and y not in seen and (x,y) not in used
            used.add((x,y));seen.update((x,y))
            if x>=b:H.append((x-b,y-b))
            elif y<b:B.append((x,y))
            else:L.append((x,y-b))
        pack.append((H,L,B))
    return pack

def constants(P,h):return [sum(h[x]*h[y] for x,y in J) for J,_,_ in P]

def tail_table(m,Q):
    T=[[1]*(m+1)]
    for j in range(1,m+1):
        P=T[-1]
        T.append([(Q-1)*P[k]+(P[k-1] if k else 0) for k in range(m+1)])
    return T

def choose(P,H,target,M):
    m=len(P);Q=2*M+1;T=tail_table(m,Q)
    Qs=[Q**j for j in range(m+1)]
    def num(k,s,r):
        return 0 if k<0 else T[s][min(k,s)]*Qs[r-s]
    init=sum(num(target,sum(abs(c)<=M for c in constants(P,h)),m) for h,_ in assignments(H))
    cur=init;shift=[];trace=[]
    for i in range(m):
        base=0;delta=[0]*Q;r=m-i-1
        for h,_ in assignments(H):
            C=constants(P,h);k=target-sum(x==y for x,y in zip(C,shift))
            if k<0:continue
            s=sum(abs(x)<=M for x in C[i+1:])
            T0=num(k,s,r);base+=T0
            if abs(C[i])<=M:delta[C[i]+M]+=num(k-1,s,r)-T0
        totals=[base+d for d in delta]
        assert all(t>=0 for t in totals) and sum(totals)==cur
        v=min(range(Q),key=lambda t:totals[t]);cur=totals[v];shift.append(v-M)
        trace.append((cur,Qs[r]))
    return tuple(shift),cur,(init,Qs[m]),tuple(trace)

def low_coefficient(C,P,h,L,target):
    total=0
    for x,w in assignments(L):
        D=[1]+[0]*target
        for j,(_,A,B) in enumerate(P):
            l=sum(x[u]*h[v] for u,v in A);q=sum(x[u]*x[v] for u,v in B)
            for k in range(target,-1,-1):
                D[k]=D[k]*C[j]+(D[k-1]*l if k else 0)+(D[k-2]*q if k>=2 else 0)
        total+=D[-1]*w
    return total

def reference(C,P,h,d):
    D={tuple(0 for _ in d):1}
    for j,(_,L,B) in enumerate(P):
        J=[((),C[j])]
        J.extend(((u,),h[v]) for u,v in L);J.extend(((u,v),1) for u,v in B)
        E={}
        for a,k in D.items():
            for V,t in J:
                if not t or any(a[v]==d[v] for v in V):continue
                z=list(a)
                for v in V:z[v]+=1
                z=tuple(z);E[z]=E.get(z,0)+t*k
        D=E
    return D.get(tuple(d),0)

def count(R,d,b=None,M=None,shift=None,audit=False):
    n=len(d);m=len(R)
    assert n and min(d)>=1 and sum(d)==2*m
    k=max(d);a=(k+1)//2
    if b is None:b=isqrt(n)//(100*k*a*a)
    if M is None:M=2*a*a*(isqrt(n)+(isqrt(n)**2!=n))
    assert 0<=b<=n and M>=0
    P=prepare(R,b,n);W,S=zip(*map(functional,d))
    L,H=W[:b],W[b:];target=sum(d[:b]);den=prod(S);dl=prod(S[:b])
    if shift is None:shift,nlive,init,trace=choose(P,H,target,M)
    else:nlive=None;init=None;trace=None
    assert len(shift)==m and all(abs(s)<=M for s in shift)
    out=live=0
    for h,w in assignments(H):
        C=[x-y for x,y in zip(constants(P,h),shift)]
        if C.count(0)>target:
            if audit:assert not reference(C,P,h,d[:b])
            continue
        live+=1
        v=low_coefficient(C,P,h,L,target)
        if audit:assert v==dl*reference(C,P,h,d[:b])
        out+=w*v
    if nlive is not None:assert nlive==live
    r,s=divmod(out,den)
    assert not s and r>=0
    return r,(live,shift,init,trace)
