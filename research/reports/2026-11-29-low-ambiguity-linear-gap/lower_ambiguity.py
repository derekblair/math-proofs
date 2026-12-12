"""Decide a bounded positive subsequence of word counts by exact support pairs."""
from collections import deque
from math import lcm

def masks(mask):
    while mask:
        b=mask & -mask
        yield b.bit_length()-1
        mask-=b

def subsets(mask):
    x=mask
    while x:
        yield x
        x=(x-1)&mask

def sup(v):return sum(1<<i for i,x in enumerate(v) if x)

def path_back(pred,last):
    W=[]
    while pred[last] is not None:
        last,c=pred[last]
        W.append(c)
    return tuple(reversed(W))

def search(starts,step):
    q=deque(starts)
    p={x:None for x in q}
    while q:
        x=q.popleft()
        for y,c in step(x):
            if y not in p:
                p[y]=(x,c)
                q.append(y)
    return p

def decide(u, alphabet, v):
    """Return (prefix, nonempty loop, suffix) or None; letter IDs are indices."""
    d=len(u);I,F=sup(u),sup(v)
    assert len(v)==d and all(len(M)==d and all(len(row)==d for row in M)
                                for M in alphabet)
    assert all(isinstance(x,int) and x>=0 for x in (*u,*v))
    assert all(isinstance(x,int) and x>=0 for M in alphabet for row in M for x in row)
    rows=[tuple(map(sup,M)) for M in alphabet]
    def post(R,c):
        r=0
        for i in masks(R):r|=rows[c][i]
        return r
    def advance(R):return [(post(R,c),c) for c in range(len(rows))]
    graph={};inv={};neutral={}
    for R in search([I],advance):
        for Rp,c in advance(R):
            M=alphabet[c]
            for Lp in subsets(Rp):
                live=[i for i in masks(R) if rows[c][i]&Lp]
                L=sum(1<<i for i in live)
                assert L
                x,y=(R,L),(Rp,Lp)
                graph.setdefault(x,[]).append((y,c))
                inv.setdefault(y,[]).append((x,c))
                if all(sum(M[i][j] for j in masks(Lp))==1 for i in live):
                    neutral.setdefault(x,[]).append((y,c))
    starts=[(I,L) for L in subsets(I)]
    reach=search(starts,lambda x:graph.get(x,()))
    goals=[(R,L) for R,L in reach if L==(R&F)]
    coreach=search(goals,lambda x:inv.get(x,()))
    live=set(reach)&set(coreach)
    # Directed DFS on the reachable, co-reachable neutral subgraph. A back
    # edge to a current ancestor supplies a nonempty directed loop.
    state={}
    for root in sorted(live):
        if root in state:continue
        dparent={root:None}
        stack=[(root,iter(neutral.get(root,())))]
        state[root]=1
        while stack:
            a,edges=stack[-1]
            item=next(edges,None)
            if item is None:
                state[a]=2;stack.pop();continue
            b,c=item
            if b not in live:continue
            if b not in state:
                state[b]=1;dparent[b]=(a,c)
                stack.append((b,iter(neutral.get(b,()))))
            elif state[b]==1:
                loop=[c]
                x=a
                while x!=b:
                    x,j=dparent[x];loop.append(j)
                return (path_back(reach,b),tuple(reversed(loop)),
                        tuple(reversed(path_back(coreach,b))))
    return None

def value(u,M,v,w):
    for c in w:u=tuple(sum(x*row[j] for x,row in zip(u,M[c])) for j in range(len(v)))
    return sum(x*y for x,y in zip(u,v))

def exact_pump(u,M,v,witness):
    """Compact form x y^(p*m) z of positive constant count."""
    x,y,z=witness;assert y
    d=len(u)
    rows=[tuple(map(sup,W)) for W in M]
    def post(R,c):
        z=0
        for i in masks(R):z|=rows[c][i]
        return z
    def pre(V,c):return sum(1<<i for i in range(d) if rows[c][i]&V)
    R=sup(u)
    for c in x:R=post(R,c)
    Rs=[R]
    for c in y:Rs.append(post(Rs[-1],c))
    L=sup(v)
    for c in reversed(z):L=pre(L,c)
    Ls=[L&Rs[-1]]
    for j in range(len(y)-1,-1,-1):
        Ls.append(Rs[j]&pre(Ls[-1],y[j]))
    Ls.reverse()
    assert Ls[0] and Rs[0]==Rs[-1] and Ls[0]==Ls[-1]
    perm={}
    for i in masks(Ls[0]):
        j=i
        for c,L in zip(y,Ls[1:]):
            bits=rows[c][j]&L
            assert bits and bits&(bits-1)==0
            target=bits.bit_length()-1
            assert M[c][j][target]==1
            j=target
        perm[i]=j
    assert set(perm)==set(perm.values())
    remain=set(perm);p=1
    while remain:
        i=next(iter(remain));r=0
        while i in remain:
            remain.remove(i)
            i=perm[i]
            r+=1
        p=lcm(p,r)
    return x,y,z,0,p
