"""Independent packet replay and literal certificates for the 36 terminal covers."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json,sys
from orbit_decompose import data_of

def bits(n):
    while n:
        i=n&(-n);yield i.bit_length()-1;n^=i

ALL=(1<<27)-1
def masks_equal(t):return sum(1<<a for a in t)
def partitions(vs,D):
    if not vs:yield [];return
    v=(vs&-vs).bit_length()-1
    for t in D[v]:
        m=masks_equal(t)
        if m&vs==m:
            for r in partitions(vs^m,D):yield [t]+r

def prepare(Ct,tri,omit):
    rr=[r for r in range(9)if not omit>>r&1]
    T=[tuple(t)for r in rr for t in Ct[r]]
    B=list(map(masks_equal,T))
    Q=[[]for _ in range(27)]
    for t in tri:
        for v in t:Q[v].append(tuple(t))
    data={}
    cache={}
    def enum(i,U,e,z):
        if i==6:
            left=ALL^U
            if left not in cache:cache[left]=list(partitions(left,Q))
            if cache[left]:data[z]=cache[left]
            return
        for j in range(9):
            if e>>j&1:continue
            k=9*i+j
            if not U&B[k]:enum(i+1,U|B[k],e|1<<j,z|1<<k)
    enum(0,0,0,0)
    return T,data

def covers(D):
    pub=[[]for _ in range(54)]
    for m in D:
        for u in bits(m):pub[u].append(m)
    def f(U,Q):
        if not U:
            yield Q;return
        V=min(([r for r in pub[j]if r&U==r] for j in bits(U)),key=len)
        for r in V:yield from f(U^r,Q+[r])
    yield from f((1<<54)-1,[])


def edges(C):
    return sum(1<<(27*a+b) for t in C for a,b in combinations(t,2))
def gen_case(T,D,constraint,Ct,graph):
    # Independently compute each chosen packet's residual vertices and local tilings.
    CC=sorted(constraint)
    def U(c):
        return sorted(set(range(27))-{p for b in bits(c)for p in T[b]})
    opts=[[edges(x)for x in D[c]]for c in CC]
    for a,b in combinations(range(9),2):
        x,y=opts[a],opts[b]
        if all(m&n for m in x for n in y):
            return dict(left=U(CC[a]),right=U(CC[b]),
                edges=sorted({tuple(p)for c in graph for p in combinations(c,2)}))
    raise AssertionError('no terminal obstruction')

A={}
for l in Path('ORBIT-PACKET-OUTER.log').read_text().splitlines():
    if l.startswith('SURVIVOR '):
       _,st,i,_,m,_,nr,*_=l.split()
       A[st,int(i),int(m)]=int(nr)
C={};Q=[]
for st,i,weight,s,G,Ct,T in json.loads(Path('ORBITS-REPS.json').read_text()):
    _,J,_,NN,sh=data_of(G,st=='CYCLIC')
    assert J==[[tuple(t)for t in C]for C in Ct] and sh==s
    assert sorted([list(t)for t in combinations(range(27),3)if t[1] in NN[t[0]] and t[2] in NN[t[0]]&NN[t[1]]])==sorted(T)
    for comb in combinations(range(9),3):
        om=sum(1<<i for i in comb)
        if (st,i,om) not in A and '--terminal-only' in sys.argv:continue
        X,D=prepare(Ct,T,om);k=0
        for S in covers(D):
            k+=1
            Q.append(gen_case(X,D,S,Ct,T)|dict(seed=st+str(i),omit=om))
        if k:
            assert A.get((st,i,om))==len(D)
            C[st,i,om]=len(D)
assert C==A and len(Q)==36
Path('ORBIT-TERMINALS.json').write_text(json.dumps(Q,separators=(',',':'))+'\n')
print('PASS',len(C),'projected masks,',len(Q),'covers, universally colliding residual tiling pairs')
