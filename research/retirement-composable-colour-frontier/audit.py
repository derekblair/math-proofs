from itertools import product
from collections import Counter

def chain(mask):
    return [0]+[mask & ~((1<<i)-1) for i in range(mask.bit_length()) if mask>>i&1]

def layer(mask,g,r):
    return {sum(v<<(r*i) for i,v in enumerate(xs)) for xs in product(chain(mask),repeat=g)}

def edges(states):
    out=set()
    for x in states:
        # Find maximal strictly smaller nonempty states, directly by bits.
        candidates=sorted((y for y in states if y and x!=y and x&y==y),key=int.bit_count,reverse=True)
        tips=[]
        for y in candidates:
            if not any(y&t==y for t in tips):
                tips.append(y)
                out.add((x,y))
    return out

def E(g,a):
    return g*a*(a+1)**(g-1)-g if a else 0

def audit(word,g):
    r=len(word); colors=set(word)
    masks={c:sum(1<<j for j,d in enumerate(word) if c==d) for c in colors}
    U=layer((1<<r)-1,g,r)
    layers={c:layer(m,g,r) for c,m in masks.items()}
    whole=U.union(*layers.values())
    assert all(x&y in whole for x in whole for y in whole)
    actual=edges(whole); abstract=edges(U);before=abstract.copy()
    count=Counter(word)
    terminal=Counter()
    for c in reversed(word):
        if c!=word[-1]:break
        terminal[c]+=1
    for c,P in layers.items():
        internal=edges(P)
        assert len(internal)==E(g,count[c])
        assert len(edges(U&P))==E(g,terminal[c])
        assert len(U&P)==(terminal[c]+1)**g
        abstract.update(internal)
        for y in P-U:
            x=0
            for i in range(g):
                local=y>>(r*i)&((1<<r)-1)
                if local:
                    x|=(((1<<r)-1)^((local&-local)-1))<<(r*i)
            abstract.add((x,y))
    assert actual==abstract
    w=len(actual)-len(whole)+2
    pred=len(before)-len(U)+2+sum(E(g,count[c])-E(g,terminal[c]) for c in colors)
    assert w==pred
    return len(whole)-1,len(actual),w

n=0
for r in range(1,7):
    for w in product(range(2),repeat=r):
        for g in range(1,4 if r<=4 else 3):
            audit(w,g);n+=1
for r in range(1,6):
    for w in product(range(3),repeat=r):
        for g in range(1,3):
            audit(w,g);n+=1
print(n,'exhaustive partition-word/product instances passed')
for r in (2,4,31):
    w=tuple(x%2 for x in range(r))
    for g in (1,2):
        cnt=Counter(w)
        t=Counter({w[-1]:1})
        E0=E(g,r)
        delta=sum(E(g,v)-E(g,t[c]) for c,v in cnt.items())
        result=E0-(r+1)**g+2+delta
        if r<=4:assert audit(w,g)[-1]==result
        print('alternating',r,'width',g,'native',E0-(r+1)**g+2,'extra',delta,'total',result)

def partitions(n,k,low=1):
    if k==0:
        if n==0:yield ()
        return
    for j in range(low,n//k+1):
        for sub in partitions(n-j,k-1,j):yield (j,)+sub

cases=0
for r in range(1,7):
    for w in product(range(2),repeat=r):
        counts=Counter(w)
        t=0
        for c in reversed(w):
            if c!=w[-1]:break
            t+=1
        def cost(g):
            return E(g,r)-(r+1)**g+2+sum(E(g,a) for a in counts.values())-E(g,t)
        for n in range(1,11):
            for k in range(1,n+1):
                q,d=divmod(n,k)
                balanced=(k-d)*cost(q)+d*cost(q+1)
                assert balanced==min(sum(cost(g) for g in P) for P in partitions(n,k))
                cases+=1
print(cases,'exact small partition budget comparisons passed')
