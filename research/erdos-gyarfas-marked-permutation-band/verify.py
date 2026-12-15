from random import Random
R=Random(19292379)
def fixture(s,T,r,i,h):
    # Literal coordinates are independently gauged per layer.
    charts=[R.sample(range(s),s) for _ in range(T)]
    def V(i,x):return i*s+charts[i][x]
    n=s*T
    E=[]
    for d in (1,r):
        for j in range(T):
            Q=list(range(s)) if d==1 else R.sample(range(s),s)
            if d==r and j in {i+b*h for b in range(18)}:
                w=Q.index(1);Q[0],Q[w]=Q[w],Q[0]
            for x,y in enumerate(Q):E.append((V(j,x),V((j+d)%T,y)))
    A=[[]for _ in range(n)]
    for q,(x,y) in enumerate(E):
        A[x].append((y,q));A[y].append((x,q))
    assert all(len(set(x for x,_ in row))==len(row)==4 for row in A)
    for a in A:R.shuffle(a)
    # Orient all actual edges exactly once by randomized Euler trails.
    done=[False]*len(E);owners=[None]*len(E)
    for x in range(n):
        while any(not done[q] for _,q in A[x]):
            u=x
            while True:
                xq=next(((v,q)for v,q in A[u] if not done[q]),None)
                if xq is None:
                    assert u==x;break
                u,q=xq;done[q]=True;owners[q]=u
    assert all(done)
    claimed=[[]for _ in range(n)]
    for q,x in enumerate(owners):claimed[x].append(n+q)
    assert all(len(row)==2 for row in claimed)
    G=[set()for _ in range(n+len(E))]
    def add(a,b):G[a].add(b);G[b].add(a)
    mids={}
    for q,(x,y) in enumerate(E,n):
        add(x,q);add(y,q);mids[min(x,y),max(x,y)]=q
    for a,b in claimed:add(a,b)
    def cycle(j):
        return [V(k,0) for k in range(i,j+1)]+[V(k,1) for k in range(j+r,i+r-1,-1)]
    def ingredients(C):
        P=[mids[min(a,b),max(a,b)] for a,b in zip(C,C[1:]+C[:1])]
        S=[];D=[]
        for z,u in enumerate(C):
            a,b=P[z-1],P[z];Q=claimed[u]
            if a in Q and b in Q:S.append(z)
            else:
                for w in (a,b):
                    if w in Q:
                        mate=next(x for x in Q if x!=w)
                        assert mate not in P
                        D.append((z,w,mate))
        assert len(D)==len(C)-2*len(S)
        return P,S,D
    def literal(C,L):
        P,S,D=ingredients(C); base=2*len(C)
        if L<base:
            assert base-L<=len(S)
            drop=set(S[:base-L]);take={}
        else:
            assert L-base<=len(D)
            drop=set();take={(z,w):o for z,w,o in D[:L-base]}
        W=[]
        for z,u in enumerate(C):
            a,b=P[z-1],P[z];W.append(a)
            if z in drop:continue
            if (z,a) in take:W.append(take[z,a])
            W.append(u)
            if (z,b) in take:W.append(take[z,b])
        assert len(W)==L and len(set(W))==L
        assert all(b in G[a] for a,b in zip(W,W[1:]+W[:1]))
    Q=1<<(32*h+3).bit_length()
    assert 32*h+4<=Q<=68*h+4
    old=-2
    spans=[]
    lengths=0
    mixed=0
    for k in range(1,18):
        C=cycle(i+k*h);_,a,b=ingredients(C)
        d=k*h;t=len(C);p=len(a)
        assert t==2*d+2 and p>=old-2
        lo,hi=2*t-p,3*t-2*p
        for L in {lo,hi,2*t}:
            literal(C,L);lengths+=1
        spans.append((lo,hi,C))
        old=p
    good=next((C for lo,hi,C in spans if lo<=Q<=hi),None)
    assert good
    literal(good,Q)
    # Site neither owns both chronological incoming nor the outgoing pair.
    for z,ww in enumerate(claimed):
        q=[z==E[w-n][0] for w in ww]
        mixed+=q[0]!=q[1]
    assert mixed>0
    return lengths+1,mixed
k=0;c=0
for h in (1,2,3,4,5,8,13,17,22,29):
    for r in (2,3,5):
        for s in (3,4):
            for i in (0,4,7):
                d,m=fixture(s,i+17*h+2*r+2,r,i,h)
                k+=d;c+=m
print('180 arbitrary Euler-mark fixtures; literal simple cycles checked',k,'mixed site instances',c)
for h in range(1,10001):
    Q=1<<(32*h+3).bit_length()
    assert 32*h+4<=Q<=68*h+4
    d=((Q-4)//(4*h))*h
    if 4*d+4==Q:continue
    assert 8*h<=d and d+h<=17*h and 4*d+4<Q<4*(d+h)+4
    # Minimal previous paired count consistent with failure of its upper endpoint;
    # monotonicity after extending the rail can lose at most two.
    first=(6*d+6-Q)//2+1
    second=max(0,first-2)
    assert 4*(d+h)+4-second<=Q
print('Independent exact bracket arithmetic through step 10000, including step one')
