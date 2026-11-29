from random import Random
R=Random(9181447)
def paths(order, E):
    nxt=dict(E)
    assert len(nxt)==len(E)==len({y for x,y in E})
    prev={y:x for x,y in E}
    rail={}
    for u in order:
        if u in prev: continue
        p=u
        for k in range(len(order)):
            assert p not in rail
            rail[p]=(u,k)
            if p not in nxt: break
            p=nxt[p]
    assert len(rail)==len(order)
    return nxt,rail
def coloring_control():
    for _ in range(500):
        n=R.randrange(5,120); order=list(range(n))
        red=[[]for _ in range(R.randrange(1,12))]
        for i in order:R.choice(red).append(i)
        E={(x,y) for a in red for x,y in zip(a,a[1:])}
        seqs=[[]for _ in range(R.randrange(1,12))]
        for i in order:R.choice(seqs).append(i)
        F={(x,y) for a in seqs for x,y in zip(a,a[1:]) if (x,y) not in E}
        w=max(sum(x<=i<y for x,y in E|F) for i in order)
        def check(E,F):
            nE,rE=paths(order,E);nF,rF=paths(order,F)
            D={}; charge=set()
            for u,v in sorted(E):
                a,i=rF[u];b,j=rF[v]
                if a==b:
                    x=nF[u]
                    assert u<x<v and rE[x][0]!=rE[u][0]
                    assert (u,x) not in charge
                    charge.add((u,x))
                else:D.setdefault((a,b),[]).append((u,v,i,j))
            for S in D.values():
                ranks=[]
                for u,v,i,j in S:
                    seq=max((a for x,y,b,c,a in ranks if c>j), default=0)+1
                    assert seq<=w
                    ranks.append((u,v,i,j,seq))
                for k in range(w+1):
                    sums=[b+c for x,y,b,c,a in ranks if a==k]
                    assert all(i<j for i,j in zip(sums,sums[1:]))
                    assert all(0<=i<n for i in sums)
            return len(charge),sum(map(len,D.values()))
        a,b=check(E,F);c,d=check(F,E)
        assert a<=d and c<=b and b+d>=max(len(E),len(F))
def literal(h,mode):
    # Positive gaps split h unequally and independently on the two rails.
    p=[0];q=[0]
    for _ in range(17):
        i=R.randrange(1,h)
        p.append(p[-1]+i);q.append(q[-1]+h-i)
    A=[('A',i) for i in range(p[-1]+1)];B=[('B',i) for i in range(q[-1]+1)]
    E=list(zip(A,A[1:]))+list(zip(B,B[1:]))+list(zip((A[i] for i in p),(B[i] for i in q)))
    G={}
    def add(x,y):
        G.setdefault(x,set()).add(y);G.setdefault(y,set()).add(x)
    mids={};claimed={u:[] for u in A+B}
    for i,(x,y) in enumerate(E):
        z=('m',i);mids[frozenset((x,y))]=z;add(x,z);add(y,z)
        owner=R.choice((x,y)) if mode=='mixed' else (x if mode=='left' else y)
        claimed[owner].append(z)
    outside=0;mates={}
    for u,L in claimed.items():
        R.shuffle(L)
        if len(L)%2:
            z=('z',outside);v=('external high',outside);outside+=1
            add(u,z);add(z,v);L.append(z)
        for x,y in zip(L[::2],L[1::2]):add(x,y);mates[x]=y;mates[y]=x
    assert all(len(G[z])==3 for z in mates)
    def ingredients(j):
        C=A[:p[j]+1]+B[:q[j]+1][::-1]
        P=[mids[frozenset((u,v))] for u,v in zip(C,C[1:]+C[:1])]
        S=[];D=[]
        for i,u in enumerate(C):
            x,y=P[i-1],P[i]
            if mates[x]==y:S.append(i)
            else:
                for z in (x,y):
                    if z in claimed[u]:D.append((i,z,mates[z]))
        assert len(D)==len(C)-2*len(S)
        return C,P,S,D
    def real(Q,C,P,S,D):
        t=len(C);s=max(0,2*t-Q);d=max(0,Q-2*t)
        assert s<=len(S) and d<=len(D)
        H={(i,z):v for i,z,v in D[:d]}
        W=[]
        for i,u in enumerate(C):
            a,b=P[i-1],P[i];W.append(a)
            if i not in S[:s]:
                if (i,a) in H:W.append(H[i,a])
                W.append(u)
                if (i,b) in H:W.append(H[i,b])
        assert len(W)==len(set(W))==Q
        assert all(v in G[u] for u,v in zip(W,W[1:]+W[:1]))
    Q=1<<((16*h+3).bit_length())
    kold=0;hit=0;count=0
    for j in range(8,18):
        C,P,S,D=ingredients(j);t=len(C);k=len(S)
        assert t==j*h+2 and k>=kold-2;kold=k
        tests={2*t-k,2*t,3*t-2*k}
        if min(tests)<=Q<=max(tests):tests.add(Q);hit+=1
        for l in tests:real(l,C,P,S,D);count+=1
    assert hit
    return count,outside
if __name__=='__main__':
    coloring_control()
    print('500 independent random rail path-cover, chain rank and charge controls')
    s=o=0
    for h in range(2,70):
        for mode in ('mixed','left','right'):
            l,m=literal(h,mode);s+=l;o+=m
    print('204 asynchronous rail fixtures:',s,'literal cycles and',o,'outside mate insertions')
    for h in range(1,10001):
        Q=1<<((16*h+3).bit_length())
        assert 16*h+4<=Q<=34*h+4
        d=(Q-4)//(2*h);t=d*h+2
        if 2*t!=Q:
            assert 8<=d<17 and 2*t<Q<2*t+2*h
            k=(3*t-Q)//2+1
            assert 2*(t+h)-(k-2)<=Q
    print('bracket arithmetic passes steps 1–10000')
