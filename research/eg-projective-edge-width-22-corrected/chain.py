"""Faithful chain-strip model from the definition of a chain, HK §3.1."""
from collections import defaultdict,deque

def raw_faces(word):
    n=len(word)
    t=n+1
    label=n+2
    for i,k in enumerate(word):
        assert k in (3,5,6,9)
        middle=tuple(range(label,label+k-3))
        yield (i,i+1)+tuple(reversed((t,)+middle))
        if middle:
            t=middle[-1]
            label+=k-3

def chain_faces(word):
    faces=tuple(raw_faces(word))
    parent={}
    def root(x):
        while x in parent:
            x=parent[x]
        return x
    for i in range(1,len(word)-1):
        if word[i]!=3:continue
        assert word[i-1]!=3 and word[i+1]!=3
        assert faces[i-1][2]==faces[i][2]==faces[i+1][-1]
        x,y=map(root,(faces[i-1][3],faces[i+1][-2]))
        if x!=y:
            parent[max(x,y)]=min(x,y)
    F=tuple(tuple(root(x) for x in f) for f in faces)
    assert len(F)==len(word)
    n=len(word)+1
    for i in range(len(F)):
        fi=F[i]
        assert set(fi[:2])=={i,i+1}
        assert len(fi)==len(set(fi))==word[i]
        assert all(x>=n for x in fi[2:])
        for j in range(i+1,len(F)):
            fj=F[j]
            S=set(fi)&set(fj)
            must=j==i+1 or (j==i+2 and word[i+1]==3)
            if must:
                assert len(S)==2
                for f in [fi,fj]:
                    assert tuple(S) in list(zip(f,f[1:]+f[:1])) or tuple(reversed(tuple(S))) in list(zip(f,f[1:]+f[:1]))
                assert len({x for x in S if x<n})==int(j==i+1)
            else:
                assert not S,(word,i,j)
    R,_=graph(word,F)
    assert all(len(ns)<=3 for ns in R.values())
    return F

def offsets(g,n):
    d={i:0 for i in range(n)}
    q=deque(d)
    while q:
        v=q.popleft()
        for w in g[v]-d.keys():
            d[w]=d[v]+1
            q.append(w)
    return d

def graph(word,F=None,odd=False):
    if F is None:
        F=chain_faces(word)
    n=len(word)+1
    g=defaultdict(set)
    P={}
    def add(a,b):
        g[a].add(b)
        g[b].add(a)
    for i in range(n-1):
        add(i,i+1)
        if odd and word[i]>5:
            continue
        f=F[i]
        for a,b in zip(f,f[1:]+f[:1]):
            add(a,b)
        if word[i]==5:
            p=f[3]
            assert p not in P
            P[p]=i
    return g,P

def check_edge_feet(word):
    F=chain_faces(word)
    n=len(word)+1
    g,_=graph(word,F)
    d=offsets(g,n)
    for x in g:
        if d[x]!=2:continue
        for y in g[x]:
            if y<=x or d[y]!=2:continue
            j=next((j for j,f in enumerate(F) if word[j]==6 and
                    set(f[3:5])=={x,y}),None)
            assert j is not None,(word,x,y)
            f=F[j]
            assert f[3] in g[f[2]] and f[1] in g[f[2]]
            assert f[4] in g[f[-1]] and f[0] in g[f[-1]]
    g,P=graph(word,F,True)
    d=offsets(g,n)
    assert max(d.values())<=2
    for x in g:
        for y in g[x]:
            if x<y and x>=n and y>=n:
                assert sorted((d[x],d[y]))==[1,2]
                u=x if d[x]==2 else y
                assert u in P
                f=F[P[u]]
                assert f[3]==u and set((f[2],f[4]))==g[u]
                assert f[1] in g[f[2]] and f[0] in g[f[4]]

def spectra(word,odd=False,hazards=False):
    n=len(word)+1
    g,P=graph(word,odd=odd)
    d=offsets(g,n)
    def dfs(v,visited,L,bits):
        if v==n-1:
            yield L+1-n,bits
        else:
            for x in g[v]-visited:
                if d[x]<=2:
                    extra=(1<<P[x]) if hazards and x in P else 0
                    yield from dfs(x,visited|{x},L+1,bits|extra)
    out=set(dfs(0,{0},0,0))
    assert (0,0) in out
    return tuple(sorted(out))

def profiles(word,max_depth=2):
    assert max_depth==2
    return sorted({m for m,_ in spectra(word)})
