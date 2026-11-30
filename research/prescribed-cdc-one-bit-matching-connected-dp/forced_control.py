from functools import lru_cache
from itertools import combinations
from random import Random

R=Random(24117)

def tree(n,k):
    # Random binary tree, plus a genuine stem leaf; every remaining vertex is trivalent.
    g=[]; labels={}
    def new():
        g.append(set())
        return len(g)-1
    def edge(a,b):
        g[a].add(b);g[b].add(a)
    def rec(m):
        a=new()
        if m==1:
            labels[a]=None
        else:
            p=R.randrange(1,m)
            edge(a,rec(p));edge(a,rec(m-p))
        return a
    r=rec(n-1)
    l=new();edge(r,l); labels[l]=None
    ls=list(labels)
    v=[i%k for i in range(n)]
    R.shuffle(v)
    labels=dict(zip(ls,v))
    assert all(len(e)==(1 if i in labels else 3) for i,e in enumerate(g))
    return g,labels

def terminal_cut(g,labels,S):
    def rec(i,p):
        if i in labels:return (10000,0) if S>>labels[i]&1 else (0,10000)
        a,b=0,0
        for j in g[i]:
            if j==p:continue
            x,y=rec(j,i)
            a+=min(x,y+1)
            b+=min(x+1,y)
        return a,b
    return min(rec(0,-1))

def exact_parity(g,labels,k,p,forced):
    a=[set(s) for s in g]
    for x,y in forced:
        a[x].remove(y);a[y].remove(x)
    def add():
        a.append(set()); return len(a)-1
    def connect(x,y):
        a[x].add(y);a[y].add(x)
    for mark in range(k):
        ports=[i for i,j in labels.items() if mark==j]
        if p>>mark&1:ports.append(add())
        if len(ports)==2:
            connect(*ports)
        elif len(ports)>=3:
            it=iter(ports)
            prev=None
            for j in range(len(ports)-2):
                l=next(it) if prev is None else add()
                if prev is not None:connect(prev,l)
                m=next(it)
                r=next(it) if j==len(ports)-3 else add()
                connect(l,m);connect(m,r);connect(r,l);prev=r
            assert next(it,None) is None
    b=[sum(1<<j for j in s) for s in a]
    @lru_cache(None)
    def pm(U):
        if not U:return True
        u=U
        best=4
        while u:
            i=(u&-u).bit_length()-1
            d=(b[i]&U).bit_count()
            if not d:return False
            if d<best:
                v=i;best=d
                if d==1:break
            u&=u-1
        nbr=b[v]&U
        V=U^(1<<v)
        while nbr:
            w=nbr&-nbr
            if pm(V^w):return True
            nbr^=w
        return False
    return pm((1<<len(a))-1)

def matching_cut(g,labels,k,forced):
    # All forced edges cross and every other edge stays inside; unique side assignment in a tree.
    forced=set(forced)
    found={}
    def rec(x,p,c):
        if x in labels:
            m=labels[x]
            if m in found and found[m]!=c:return False
            found[m]=c
        for y in g[x]:
            if y==p:continue
            if not rec(y,x,c^int((min(x,y),max(x,y)) in forced)):return False
        return True
    if not rec(0,-1,0):return None
    s=sum(c<<m for m,c in found.items())
    if s in (0,(1<<k)-1):return None
    return s

cases3=cases4=odd_seam=stars=0
for k in range(2,7):
    want=6 if k<5 else 3
    checked=0
    for trial in range(1200):
        g,labels=tree(5*k+4,k)
        if min(terminal_cut(g,labels,s) for s in range(1,1<<(k-1)))<4:continue
        E=[(i,j)for i,h in enumerate(g)for j in sorted(h)if i<j]
        tested=[]
        for i,ns in enumerate(g):
            if len(ns)==3:
                tested.append(tuple(sorted((min(i,j),max(i,j)) for j in ns)))
        for r in range(1,4):
            tested.extend(tuple(R.sample(E,r))for _ in range(12))
        for F in tested:
            star=len(F)==3 and len(set.intersection(*(set(q) for q in F)))>0
            for p in R.sample([u for u in range(1<<k) if u.bit_count()%2==0],
                              min(3,1<<(k-1))):
                assert exact_parity(g,labels,k,p,F)==(not star),(k,F,p,star)
                cases3+=1
                stars+=star
        allowed=[]
        for F in combinations(E,4):
            if len({a for q in F for a in q})!=8:continue
            if R.random()>0.025:continue
            allowed.append((F,matching_cut(g,labels,k,F)))
        pos=[e for e in allowed if e[1] is not None]
        neg=[e for e in allowed if e[1] is None]
        for F,S in pos[:30]+neg[:70]:
            P=[u for u in range(1<<k) if u.bit_count()%2==0]
            pp=R.sample(P,min(3,len(P)))
            if S is not None:
                pp.extend([u for u in P if (u&S).bit_count()%2][:1])
            for p in pp:
                obstruction=S is not None and (p&S).bit_count()%2==1
                assert exact_parity(g,labels,k,p,F)==(not obstruction),(k,F,S,p)
                cases4+=1
                odd_seam+=obstruction
        checked+=1
        if checked==want:break
    print('MARKS',k,'robust trees',checked,flush=True)
print('PASS 1–3 forced edges',cases3,'full-star negatives',stars,
      '4 forced matching edges',cases4,'odd whole-cut negatives',odd_seam,flush=True)
# A designed nonvacuous four-edge whole terminal cut. Four disjoint A-to-B
# paths (adjacent pairs on the backbone) certify the lower bound four.
core=10
g=[set() for _ in range(core)]
def ed(x,y):
    g[x].add(y);g[y].add(x)
for j in range(core-1):ed(j,j+1)
labels={}
f=[]
for j in range(core):
    for _ in range(2 if j in (0,core-1) else 1):
        q=len(g);g.append(set());ed(j,q)
        labels[q]=int(j in (1,3,5,7))
        if labels[q]:f.append((j,q))
assert terminal_cut(g,labels,1)==4 and len(f)==4
S=matching_cut(g,labels,2,f)
assert S in (1,2)
assert exact_parity(g,labels,2,0,f)
assert not exact_parity(g,labels,2,3,f)
assert all(exact_parity(g,labels,2,3,s) for s in combinations(f,3))
print('PASS planted four-force even/odd cut and every three-edge subcase')
