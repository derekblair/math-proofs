"""Expand precisely the tiny unresolved e=0 grouped profiles."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
import json,sys

@cache
def code(T):return '('+''.join(z+code(C) for z,C in T)+')'
def node(children):return tuple(sorted(children,key=lambda z:z[0]+code(z[1])))
@cache
def n(T):return 1+sum(n(C) for s,C in T)
@cache
def leaves(T):return sum(leaves(C) for s,C in T) if T else 1

def surplus(b,le):
    if b<=2:return 0
    if le==2:return int(b in (3,5,7))
    cap=min(31 if b==16 and le<14 else 2*b-2,3*(b+le)//2-2)
    if le==3 and b>=5:cap=min(cap,b+1)
    return cap-b

@cache
def rooted(b):
    if b==1:return ((),)
    descendants=[(k,s,T) for k in range(1,b) for T in rooted(k) for s in ('+','-')]
    def emit(r,j,L):
        if r==0:yield node(L);return
        for i in range(j,len(descendants)):
            k,s,T=descendants[i]
            if k>r:break
            yield from emit(r-k,i,L+((s,T),))
    R=tuple(emit(b-1,0,()))
    assert len(R)==len(set(R))==[0,1,2,7,26,107,458,2058,9498,44947,216598][b]
    return R

@cache
def negative(m,l):
    if m==0:return ((),) if l==0 else ()
    if not (0<l<=m):return ()
    D=[(s,leaves(T),T) for s in range(1,m+1) for T in rooted(s)]
    def go(r,l,j,L):
        if r==0:
            if l==0:yield L
            return
        for i in range(j,len(D)):
            k,a,T=D[i]
            if k>r:break
            if a<=l:yield from go(r-k,l-a,i,L+(T,))
    return tuple(go(m,l,0,()))

def normalize_profile(x):
    b,l,d,p=x
    return (b,l,d,tuple(sorted(map(normalize_profile,p))))
    
def multiset(expand,ps):
    cnt=Counter(ps)
    choices=[combinations_with_replacement(expand(p),a) for p,a in sorted(cnt.items())]
    for row in product(*choices):
        yield tuple(z for g in row for z in g)

@cache
def branch(P):
    b,l,d,ps=P
    if b==1:
        assert P==(1,1,0,())
        return ((),)
    M=b-1-sum(q[0] for q in ps)
    L=l-sum(q[1] for q in ps)
    assert 0<=M<=10
    C=tuple(U for A in multiset(branch,ps) for B in negative(M,L)
            if surplus(b,l+(len(A)+len(B)==1))==d
            for U in [node([('+',T) for T in A]+[('-',T) for T in B])])
    assert len(C)==len(set(C))
    assert all(n(U)==b and leaves(U)==l for U in C)
    return C

def graph(T):
    A=[]
    def visit(P):
        i=len(A);A.append([])
        for s,R in P:
            j=visit(R);d=1 if s=='+' else -1
            A[i].append([j,d]);A[j].append([i,-d])
        return i
    visit(T)
    assert len(A)==32 and sum(d==-1 for i,d in A[0])==14 and all(len(A[i])==1 for i,d in A[0] if d==-1)
    assert sum(d==1 for i,d in A[0])<16 and max(map(len,A[1:]))<=16
    return A


groups=0;weights=0;seen=set()
for g,line in enumerate(sys.stdin):
    r=json.loads(line)
    P=tuple(map(normalize_profile,r["p"]))
    w=0;groups+=1
    for branches in multiset(branch,P):
        T=node([('-',())]*14+[('+',())]+[('+',x) for x in branches])
        key=code(T)
        assert key not in seen;seen.add(key)
        w+=1
        assert r["sh"]=="+".join(map(str,sorted(n(t) for t in branches)))
        print(json.dumps({'k':r["sh"],'g':g,'key':key,'A':graph(T)},separators=(',',':')))
    assert w==int(r['w']),(r,w)
    weights+=w
print('exact general expansion coverage',groups,weights,file=sys.stderr)
