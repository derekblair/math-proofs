from itertools import product
from pathlib import Path

def literal(w):
    out=set()
    for walk in product((1,2,3), repeat=len(w)):
        walk=(1,)+walk
        if any(x==y for x,y in zip(walk,walk[1:])): continue
        loads=[0]*6
        for a,x,y in zip(w,walk,walk[1:]): loads[a]^=x^y
        out.add((walk[-1],tuple(loads)))
    return out

def key(w):
    labels=[]
    for a in w:
        if a not in labels: labels.append(a)
    return tuple(labels.index(a) for a in w)

rules={}
for line in Path('RULES.txt').read_text().splitlines():
    a,b=(tuple(map(int,s)) for s in line.split())
    assert key(a)==a and len(b) in (2,3) and len(b)<len(a)
    assert set(b)<=set(a) and literal(b)<=literal(a)
    assert a not in rules
    rules[a]=b
words=[()]
counts=[1]
for n in range(1,11):
    nxt=[]
    for prefix in words:
        for a in range(6):
            w=prefix+(a,)
            if w!=key(w): continue
            if any(sum(w[i:].count(t)%2 for t in range(6))<=1 or key(w[i:]) in rules for i in range(n-1)): continue
            nxt.append(w)
    words=nxt
    counts.append(len(words))
assert counts==[1,1,1,1,1,2,4,9,18,13,0]
print(len(rules),'literal rewrites checked at all three terminal colors')
print(counts)
