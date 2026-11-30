#!/usr/bin/env python3
from random import Random

n=6
def groups(k):
    states=[()]
    for _ in range(k):
        states=[a+(j,) for a in states for j in range(max(a,default=-1)+2)]
    return [[sum(1<<i for i in range(k) if a[i]==j) for j in range(max(a)+1)] for a in states]
part=groups(n)
base=[n-len(p) for p in part]
cross=[[int(sum(bool(m&b) for b in p)>1) for p in part] for m in range(1<<n)]

def indexed(T):
    if isinstance(T,int):return (1<<T,None)
    a,b=map(indexed,T)
    return a[0]|b[0],(a,b)

def fast(T,H):
    """Exact factor rank score at every candidate edge, seed outside T."""
    out=[]
    counts=[0]*len(part)
    def visit(t,o):
        m,ch=t
        c=cross[m] if o else ([0]*len(part) if ch is None else
               [a|b for a,b in zip(cross[ch[0][0]],cross[ch[1][0]])])
        out.append(min(a+b+d for a,b,d in zip(base,counts,c)))
        if ch:
            for i in (0,1):
                q=cross[ch[1-i][0]]
                for j,x in enumerate(q):counts[j]+=x
                visit(ch[i],not o)
                for j,x in enumerate(q):counts[j]-=x
    visit(indexed(T),H)
    return out

def slow(T,H):
    out=[]
    def go(t,prefix,o):
        m,ch=t
        last=(m,) if o or ch is None else (ch[0][0],ch[1][0])
        Fs=prefix+[last]
        out.append(min(n-len(pi)+sum(any(sum(bool(v&g) for g in pi)>1 for v in f) for f in Fs)
                       for pi in part))
        if ch:
            for i in (0,1):
                go(ch[i],prefix+[(ch[1-i][0],)],not o)
    go(indexed(T),[],H)
    return out

rng=Random(41253011)
def build(xs):
    if len(xs)==1:return xs[0]
    j=rng.randrange(1,len(xs))
    return build(xs[:j]),build(xs[j:])

nodes=pass0=pass1=0
for i in range(40):
    leaves=rng.randrange(8,48)
    T=build([rng.randrange(n) for _ in range(leaves)])
    for h in (False,True):
        a=fast(T,h);b=slow(T,h)
        assert a==b
        nodes+=len(a)
        if h:pass1+=sum(y==5 for y in a)
        else:pass0+=sum(y==5 for y in a)
print("support-only all-path DFS vs exact repeated paths",80,"roots",nodes,"candidate stem edges")
print("full-rank flagged endpoints by initial V/H",pass0,pass1)
