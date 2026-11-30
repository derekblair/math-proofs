#!/usr/bin/env python3
"""Canonical dihedral orbits of all minimal four-mark counterexamples."""
from collections import Counter,defaultdict
from itertools import permutations
from pathlib import Path
import re,sys

n=11
V=tuple(range(n))
full=(1<<n)-1
def e(u,v):return tuple(sorted((u,v)))
def cyc(p):return frozenset(e(u,v) for u,v in zip(p,p[1:]+p[:1]))
R=cyc(V)

def can(M,B):
    def act(i,s,t):return (s*i+t)%n
    out=[]
    for s in (-1,1):
        for t in V:
            w=lambda a:tuple(sorted(e(act(x,s,t),act(y,s,t)) for x,y in a))
            out.append((w(M),w(B)))
    return min(out),len(set(out))

def conn(E,left):
    todo=[(left&-left).bit_length()-1]
    seen=1<<todo[0]
    while todo:
        x=todo.pop()
        for u,v in E:
            if x!=u and x!=v:continue
            y=u^v^x
            if left>>y&1 and not seen>>y&1:
                seen|=1<<y;todo.append(y)
    return seen==left

G=defaultdict(list)
seen=set()
data=Path(sys.argv[1] if len(sys.argv)>1 else 'four-marked-order11-full.txt').read_text().splitlines()
for line in data[:-1]:
    parts=line.split()
    assert parts[:3]==['SINGLETON','11','marks'] and parts[7]=='blue'
    M=frozenset(e(i,(i+1)%n) for i in map(int,parts[3:7]))
    B=cyc(tuple(map(int,parts[8:19])))
    assert not (R&B) and len(R)==len(B)==n
    assert len({v for ed in M for v in ed})==8
    assert (M,B) not in seen
    seen.add((M,B))
    key,sz=can(M,B)
    G[key].append((M,B,sz))
assert re.fullmatch(r'exhaustive 11 blue 157931 mark lists 55 checked 8686205 singleton graphs 176 singleton trials 176',data[-1])
assert len(seen)==176
print(len(G),'isomorphism classes;',dict(sorted(Counter(len(w) for w in G.values()).items())),'orbit sizes (size: classes)')
properties=Counter()
spacing=Counter()
for i, (key,L) in enumerate(sorted(G.items()),1):
    assert len(L)==L[0][2]
    M,B,sz=L[0]
    E=R|B
    s=sorted(x for x in V if e(x,(x+1)%n) in M)
    spacing[tuple(sorted((s[(i+1)%4]-s[i])%n for i in range(4)))]+=1
    vc=min(k for k in range(1,5) if any(not conn(E,full^s) for s in range(1,1<<n) if s.bit_count()==k))
    cut=min(sum(bool(s>>x&1)!=bool(s>>y&1) for x,y in E) for s in range(1,1<<n) if 2<=s.bit_count()<=5)
    properties[vc,cut]+=1
    print(i,'orbit',sz,'connectivity',vc,'nontrivial edge cut',cut,'marks',*sorted(M),'blue_edges',*sorted(B))
print('class tally by (vertex connectivity, min nontrivial edge cut):',dict(sorted(properties.items())))
print('class tally by sorted red mark gaps:',dict(sorted(spacing.items())))
assert properties=={(4,6):8} and spacing=={(2,3,3,3):8}

# Separately: three disjoint marks can have odd decomposition parity.
r=(0,1,2,4,3,5);b=(0,2,3,1,5,4)
g=cyc(r)|cyc(b);m={(0,1),(2,4),(3,5)}
assert len(g)==12 and m<=cyc(r)
def smallconn(E):
    s={0}
    for _ in range(6):
        s|={v for u,v in E if u in s}|{u for u,v in E if v in s}
    return len(s)==6
c=[cyc((0,)+a) for a in permutations(range(1,6)) if a[0]<a[-1] and m<=cyc((0,)+a)<=g]
q=sum(smallconn(g-H) for H in c)
assert len(c)==4 and q==3
print('minimum three-mark parity example:',len(c),'Hamilton cycles through all three;',q,'Hamilton complements')
