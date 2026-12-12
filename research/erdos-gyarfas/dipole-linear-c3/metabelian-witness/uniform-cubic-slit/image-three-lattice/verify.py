"""Independent integer verifier: no SymPy and no discovery search."""
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

ZERO = (0,0,0)
J = (0,0,1)
BASIS = ((1,0,0),(0,1,0))
ROOT = ((0,0,3),)

def sub(u,v): return tuple(a-b for a,b in zip(u,v))
def mul(n,u): return tuple(n*a for a in u)
def add(u,v): return tuple(a+b for a,b in zip(u,v))
def key(xs): return tuple(map(tuple,xs))

def nf(L):
    piv = [(max(i for i,a in enumerate(c) if a != 0),c) for c in L]
    assert [i for i,_ in piv] == sorted({i for i,_ in piv})
    assert all(c[i]>0 for i,c in piv)
    def reduce(v):
        for i,c in reversed(piv):
            v=sub(v,mul(v[i]//c[i],c))
        return v
    return reduce

def verify(s):
    records = json.loads(Path(f'chart{s}.json').read_text())
    tab = {key(L):row for L,row in records}
    assert len(records)==len(tab) and ROOT in tab
    seen=set()
    stack=set()
    lengths=Counter()
    def N(v): return (s*v[0]+(s+1)*v[1])%3
    def visit(L):
        assert L not in stack
        if L in seen:return
        stack.add(L); seen.add(L)
        reduce=nf(L)
        row=tab[L]
        admissible=reduce(J)!=ZERO and all(N(v)==0 for v in L) and all(
            reduce(b) not in {ZERO,reduce(J),reduce(mul(-1,J))} for b in BASIS
        )
        if row is None:
            assert not admissible
            stack.remove(L)
            return
        assert admissible
        path, children = row
        ch = [key(C) for C in children]
        assert len(ch)==len(set(ch)) and all(C in tab and C!=L for C in ch)
        V = [(tag,tuple(vec)) for tag,vec in path]
        n = len(V)
        assert n in (4,8,16,32) and len(set(V)) == n
        assert all(0<=t<4 and reduce(u)==u for t,u in V)
        lengths[n]+=1
        for (x,u),(y,v) in zip(V,V[1:]+V[:1]):
            if x>y:x,u,y,v=y,v,x,u
            if (x,y)==(0,3):assert u==v
            else:
                assert (x,y) in {(0,1),(2,3)}
                assert u==v or reduce(add(add(u,mul(N(u),J)),BASIS[x//2]))==v
        covered=set()
        for (x,u),(y,v) in combinations(V,2):
            if x!=y:continue
            d=sub(u,v)
            assert reduce(d)!=ZERO
            if N(d)!=0:continue
            matched=False
            for C in ch:
                R=nf(C)
                if R(d)!=ZERO or not all(R(c)==ZERO for c in L):continue
                # Every generator of C must lie in the old lattice plus Z*d.
                # These are explicit coefficient existence checks, not a
                # heuristic: failure never counts as a valid child.
                if not all(any(reduce(sub(c,mul(t,d)))==ZERO for t in range(-32,33))
                           for c in C):continue
                matched=True;covered.add(C)
            assert matched,(s,L,d)
        assert set(ch)==covered,(s,L)
        for C in ch:visit(C)
        stack.remove(L)
    visit(ROOT)
    assert seen==set(tab)
    return len(tab),len(tab)-sum(lengths.values()),sorted(lengths.items())

for s in range(3):
    print('chart', s, verify(s))
