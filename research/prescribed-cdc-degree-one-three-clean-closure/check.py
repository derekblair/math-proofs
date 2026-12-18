from collections import Counter
from itertools import product
from pathlib import Path

def span(v):
    s={0}
    for d in v:
        s |= {x^d for x in s}
    return len(s)
tags=[(a,b) for a in range(5) for b in range(a+1,5) if (a,b)!=(0,1)]
pairs=((0,8),(1,7),(5,6))
single=(2,3,4)
def good(raw):
    for orders in product(range(2),repeat=3):
        hues=[None]*9
        for i,x in zip(single,raw[:3]): hues[i]=x
        for P,c,j in zip(pairs,raw[3:],orders):
            k=[x for x in (1,2,3) if x!=c]
            for i,h in zip(P,k[::(-1 if j else 1)]): hues[i]=h
        if span((h<<(2*a))^(h<<(2*b)) for (a,b),h in zip(tags,hues))==256:
            return True
    return False

def fixture(edges, short, at, which):
    R=99
    E=[]; rare=[]
    for i,(u,v) in enumerate(edges):
        if i not in short:E.append((u,v));continue
        w=20+i;p=40+i
        E.extend(((u,w),(v,w),(w,p)))
        if i==at: R=p
        elif i in which: rare.append(p)
    return R,rare,E

def check(E,R,rare):
    adj={}
    for i,(a,b) in enumerate(E):
        adj.setdefault(a,[]).append((b,i));adj.setdefault(b,[]).append((a,i))
    def cut(v,p,s):
        if len(adj[v])==1:return int(v in rare)!=s
        return min(sum(cut(w,v,t) for w,i in adj[v] if w!=p)+(t!=s) for t in (0,1))
    w,i=adj[R][0]
    if min(cut(w,R,0),cut(w,R,1))<3: return 'cut'
    def possible(v,p,c):
        ch=[x for x,i in adj[v] if x!=p]
        if not ch:yield {v:c};return
        cc=[a for a in (1,2,3) if a!=c]
        for a,b in (cc,cc[::-1]):
            for x in possible(ch[0],v,a):
                for y in possible(ch[1],v,b):
                    yield x|y
    for c in possible(w,R,1):
        bit=0
        for p in rare: bit^=c[p]>>1
        if bit and good(tuple(c[j] for j in range(6))):return 'good'
    return 'hard'

if __name__=='__main__':
    counts=Counter()
    for line in (Path(__file__).parent/'PREVIOUS-GEOMETRY.txt').read_text().splitlines():
        if not line.startswith('HIGH '):continue
        left,right=line.split('|'); _,m,_=left.split()
        edges=[tuple(map(int,p.split(','))) for p in right.split()]
        short=[i for i in range(9) if (int(m)>>i)&1]
        for at in short:
            other=[i for i in short if i!=at]
            for assign in product((0,1),repeat=len(other)):
                which=[i for i,b in zip(other,assign) if b]
                R,rare,E=fixture(edges,short,at,which)
                x=check(E,R,rare)
                counts[x]+=1
                if x=='hard': print('HARD',short,at,which,edges)
    print(dict(counts));assert not counts['hard']
