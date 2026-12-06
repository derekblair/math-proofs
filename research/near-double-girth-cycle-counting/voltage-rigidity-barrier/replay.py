from collections import Counter,deque
from itertools import product
def make(p,r,ell,m):
    g=(p if r==0 else 4)
    assert m>4*g*max(map(abs,ell))
    if r:
        Y=list(product(range(p),repeat=r))
        marks=[]
        for i in range(r):
            marks.append((lambda x,i=i:tuple((u+(j==i))%p for j,u in enumerate(x)),
                          lambda x,i=i:tuple((u-(j==i))%p for j,u in enumerate(x))))
        word=[(0,1),(1,1),(0,-1),(1,-1)]
    else:
        Y=list(product(range(p),repeat=3))
        marks=[(lambda x:((x[0]+1)%p,x[1],x[2]),lambda x:((x[0]-1)%p,x[1],x[2])),
               (lambda x:(x[0],(x[1]+1)%p,(x[2]+x[0])%p),
                lambda x:(x[0],(x[1]-1)%p,(x[2]-x[0])%p))]
        word=[(0,1)]*p
    assert sum(ell[i]*s for i,s in word)==0
    P=list(product(Y,range(m)))
    A={v:set() for v in P}
    for x,c in P:
        for i,(f,rev) in enumerate(marks):
            A[x,c].update(((f(x),(c+ell[i])%m),(rev(x),(c-ell[i])%m)))
    x=Y[0];u=(x,0);i,s=word[0];v=(marks[i][s<0](x),s*ell[i]%m)
    def shift(y):
        x,c=y;return x,(c+m//2)%m
    a,b=shift(u),shift(v)
    B={x:set(D) for x,D in A.items()}
    for x,y in ((u,v),(a,b)):B[x].remove(y);B[y].remove(x)
    for x,y in ((u,a),(v,b)):
        assert y not in B[x]
        B[x].add(y);B[y].add(x)
        Q={x}
        for j in range(g-1):
            Q={w for z in Q for w in B[z] if {z,w}!={x,y}}
            assert y not in Q
    def con(G):
        seen={u};Q=deque([u])
        while Q:
            x=Q.popleft()
            for y in G[x]:
                if y not in seen:seen.add(y);Q.append(y)
        return len(seen)
    assert con(A)==con(B)==len(P)
    d=2*len(marks)
    assert all(len(A[x])==len(B[x])==d for x in P)
    def traced(G,o):
        N=[0]*(g+1)
        def go(p):
            if len(p)>1 and p[-1]==o and p[1]!=p[-2]:N[len(p)-1]+=1
            if len(p)<=g:
                for x in G[p[-1]]:
                    if len(p)==1 or x!=p[-2]:go(p+(x,))
        go((o,));return tuple(N)
    T=traced(A,u);assert not any(T[:-1]) and T[-1]>0
    S=Counter(traced(B,x) for x in P)
    assert all(not any(t[:-1]) and t[-1]<=T[-1] for t in S)
    assert T in S and all(traced(B,x)[-1]<T[-1] for x in (u,v,a,b))
    rad=(g-2)//2
    def balls(G,o):
        D={o:0};Q=deque([o])
        while Q:
            x=Q.popleft()
            if D[x]==rad:continue
            for y in G[x]:
                if y not in D:D[y]=D[x]+1;Q.append(y)
        assert sum(len(G[x]&D.keys()) for x in D)==2*(len(D)-1)
        return len(D)
    assert len({balls(B,x) for x in P})==1
    print('fixture',p,r,ell,m,'n',len(P),'g',g,'ball radius',rad,'irregular roots',len(P)-S[T])

make(5,2,(1,2),43)
make(5,3,(1,-1,2),43)
make(5,0,(0,1),31)
print('PASS three exact connected degree-preserving switches, no new short cycles, full girth profiles and uniform rooted balls')
