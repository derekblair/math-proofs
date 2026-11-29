# Deterministic replay of a literal R=8 fixture. The written extension holds
# simultaneously for every prescribed R, no probabilistic completion assumed.
from collections import deque
def build(c,R):
    b=1+3*(2**(R-1)-1); n=2*((5*b+2*R//3+2)//2+1)
    G=[set() for _ in range(n)]
    def add(x,y): G[x].add(y);G[y].add(x)
    def rem(x,y):G[x].remove(y);G[y].remove(x)
    C=set()
    for u in range(c):
        v=(u+1)%c;add(u,v);C.add(tuple(sorted((u,v))))
    def ball(u):
        Q=deque([(u,0)]);S={u}
        while Q:
            x,d=Q.popleft()
            if d==R-1:continue
            for y in G[x]-S:
                S.add(y);Q.append((y,d+1))
        return S
    D=set(range(n));sw=0
    while D:
        u=min(D);U=ball(u);F=D-U
        if F:
            v=min(F);add(u,v)
        else:
            v=u if len(G[u])<=1 else min(D-{u})
            U|=ball(v)
            x,y=next((x,y) for x in range(n) if x not in U for y in sorted(G[x]) if y>x and y not in U and (x,y) not in C)
            rem(x,y);add(u,x);add(v,y);sw+=1
        for z in {u,v}:
            if len(G[z])==3:D.remove(z)
    Q=[0];S={0}
    for x in Q:
        for y in sorted(G[x]-S): S.add(y);Q.append(y)
    return [{i[y] for y in G[x]} for i in [{x:k for k,x in enumerate(Q)}] for x in Q],Q.index(1),sw
def counts(G,R):
    C=[0]*(R+1)
    def go(s,x,W):
        for y in G[x]:
            if y==s:
                if len(W)>=3:C[len(W)]+=1
            elif y>s and y not in W and len(W)<R:
                go(s,y,W+[y])
    for x in range(len(G)):go(x,x,[x])
    assert not any(x%2 for x in C)
    return {j:x//2 for j,x in enumerate(C) if x}
A,a,x=build(4,8);B,b,y=build(8,8)
assert counts(A,8)=={4:1} and counts(B,8)=={8:1}
print('completion A order',len(A),'switches',x,'cycles through 8 =',counts(A,8))
print('completion B order',len(B),'switches',y,'cycles through 8 =',counts(B,8))
for G,i in ((A,a),(B,b)):G[0].remove(i);G[i].remove(0)
n=len(A);G=A+[{n+x for x in S} for S in B]
for u,v in ((0,n),(a,n+b)):G[u].add(v);G[v].add(u)
assert all(len(S)==3 for S in G)
K=counts(G,8)
assert not K
print('spliced order',len(G),'cubic; no cycle through 8')
