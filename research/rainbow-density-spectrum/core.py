"""Exact integer rainbow 2-factor counting, deterministic shifts, polynomial space."""
from itertools import product
from math import isqrt
NODES=(-1,0,1)

def assignments(h):
    for x in product(NODES,repeat=h):yield x,(-2)**x.count(0)

def prepare(R,b):
    n=len(R);pack=[];used=set()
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

def constants(P,h):
    return [sum(h[x]*h[y] for x,y in J) for J,_,_ in P]

def tail_table(n,Q):
    T=[[1]*(n+1)]
    for m in range(1,n+1):
        old=T[-1]
        T.append([(Q-1)*old[k]+(old[k-1] if k else 0) for k in range(n+1)])
    return T

def choose(P,b,M):
    n=len(P);Q=2*M+1;h=n-b;T=tail_table(n,Q)
    powers=[Q**i for i in range(n+1)]
    def num(k,m,r):
        return 0 if k<0 else T[m][min(k,m)]*powers[r-m]
    initial=0
    for x,_ in assignments(h):
        m=sum(-M<=c<=M for c in constants(P,x))
        initial+=num(2*b,m,n)
    cur=initial;shift=[];trace=[]
    for j in range(n):
        score0=0;delta=[0]*Q;r=n-j-1
        for x,_ in assignments(h):
            C=constants(P,x)
            z=sum(a==c for a,c in zip(shift,C))
            k=2*b-z
            if k<0:continue
            m=sum(-M<=a<=M for a in C[j+1:])
            N0=num(k,m,r)
            score0+=N0
            if -M<=C[j]<=M:delta[C[j]+M]+=num(k-1,m,r)-N0
        score=[score0+d for d in delta]
        assert all(s>=0 for s in score) and sum(score)==cur
        u=min(range(Q),key=lambda j:score[j]);shift.append(u-M);cur=score[u]
        trace.append((cur,Q**r))
    return tuple(shift),cur,(initial,Q**n),tuple(trace)

def coefficient(C,P,h,b):
    target=2*b;total=0
    for x,w in assignments(b):
        D=[1]+[0]*target
        for k,(_,L,B) in enumerate(P):
            l=sum(x[u]*h[v] for u,v in L)
            q=sum(x[u]*x[v] for u,v in B)
            for i in range(target,-1,-1):
                D[i]=D[i]*C[k]+(D[i-1]*l if i else 0)+(D[i-2]*q if i>=2 else 0)
        total+=D[-1]*w
    return total   # 2^b times the desired low coefficient

def coeff_dp(C,P,h,b):
    D={0:1}
    for k,(_,L,B) in enumerate(P):
        J=[((),0,C[k])]
        J.extend(((u,),1<<(2*u),h[v]) for u,v in L)
        J.extend(((u,v),(1<<(2*u))|(1<<(2*v)),1) for u,v in B)
        next={}
        for s,a in D.items():
            for ix,dx,coeff in J:
                if not coeff or any((s>>(2*u))&3==2 for u in ix):continue
                dst=s+dx
                next[dst]=next.get(dst,0)+coeff*a
        D=next
    return D.get(sum(2<<(2*i) for i in range(b)),0)

def count(R,b=None,M=None,shift=None,audit=False):
    n=len(R)
    if b is None:b=isqrt(n)//100
    if M is None:M=isqrt(4*n)+(isqrt(4*n)**2!=4*n)
    assert 0<=b<=n and M>=0
    P=prepare(R,b)
    if shift is None:shift,bound,initial,trace=choose(P,b,M)
    else:bound=None;initial=None;trace=None
    assert len(shift)==n and all(-M<=x<=M for x in shift)
    total=live=0
    for h,w in assignments(n-b):
        C=[c-a for c,a in zip(constants(P,h),shift)]
        if C.count(0)>2*b:
            if audit:assert coeff_dp(C,P,h,b)==0
            continue
        live+=1
        v=coefficient(C,P,h,b)
        if audit:assert v==(1<<b)*coeff_dp(C,P,h,b)
        total+=v*w
    if bound is not None:assert live==bound
    z,r=divmod(total,1<<n)
    assert not r and z>=0
    return z,(live,shift,initial,trace)
