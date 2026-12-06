"""Exact signed polynomial-space ATSP with a supplied one-sided typed core."""
import argparse
from itertools import combinations, permutations, product
from fractions import Fraction
from pathlib import Path
from random import Random
import importlib.util

_spec=importlib.util.spec_from_file_location(
    'block_core',Path(__file__).with_name('block-additive-core-tsp.py'))
_base=importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_base)


def euler(P,a):
    if any(sum(P[i*a+j] for j in range(a))!=sum(P[j*a+i] for j in range(a))
           for i in range(a)):
        return False
    edges=[(i,j) for i in range(a) for j in range(a) if P[i*a+j]]
    active={x for edge in edges for x in edge}
    if not active:return False
    seen={min(active)}
    while True:
        more=seen|{i for i,j in edges if j in seen}|{j for i,j in edges if i in seen}
        if more==seen:return seen==active
        seen=more


def match(M):
    if not M:return 0
    q=len(M)
    B=max((abs(v) for line in M for v in line if v is not None),default=0)
    penalty=2*q*B+1
    val=_base.assignment([[penalty if v is None else v for v in line] for line in M])
    return val if val<=q*B else None


def minimum(a,b):
    return b if a is None or (b is not None and b<a) else a


def ordinary(w):
    n=len(w)
    if n<=1:return 0
    ans=None
    for t in range(1,n):
        D=_base.cover_profiles(w,tuple(range(n)),(0,),(t,),{0:0},{t:0},1,1)
        for value in D.values(): ans=minimum(ans,value+w[t][0])
    assert ans is not None
    return ans


def solve(w,core,own,K,rows=None,cols=None):
    n=len(w)
    if n<=1:return 0
    U=tuple(sorted(set(core)))
    V=tuple(x for x in range(n) if x not in U)
    a=len(K)
    if not a or not all(len(k)==n for k in K):
        raise ValueError('provide one arbitrary K[i,v] profile over label indices per row type')
    if any(not 0<=own[u]<a for u in U):raise ValueError('invalid row type')
    rows=[0]*n if rows is None else rows
    cols=[0]*n if cols is None else cols
    W=[[None if x==y else w[x][y]-rows[x]-cols[y] for y in range(n)] for x in range(n)]
    if any(W[x][y]!=K[own[x]][y] for x in U for y in U if x!=y):
        raise ValueError('invalid supplied one-sided representation')
    shift=sum(rows)+sum(cols)
    p,m=len(U),len(V)
    if p<=m:return ordinary(W)+shift
    caps=(p,)*(a*a)

    def middle_rows(H, labels):
        return [[K[i][u] if own[u]==j else None for u in labels]
                for i in range(a) for j in range(a) for _ in range(H[i*a+j])]

    ans=None
    if not V:
        for H in _base.histograms(caps,p):
            if euler(H,a):ans=minimum(ans,match(middle_rows(H,U)))
        assert ans is not None
        return ans+shift
    for d in range(1,min(m,p//2)+1):
        for s in range(min(m-d,p-2*d)+1):
            for C in combinations(U,s):
                X=V+C
                other=tuple(u for u in U if u not in C)
                Wc=[line.copy() for line in W]
                for x in C:
                    for y in C: Wc[x][y]=None
                for src in combinations(V,d):
                    for sink in combinations(V,d):
                        for roles in product(range(a),repeat=2*d):
                            pred=dict(zip(src,roles[:d]))
                            entry=dict(zip(sink,roles[d:]))
                            path=_base.cover_profiles(Wc,X,src,sink,pred,entry,a,a)
                            if not path:continue
                            boundary=[[K[pred[x]][u]+W[u][x] for u in other] for x in src]
                            boundary+=[[W[y][u] if own[u]==entry[y] else None for u in other] for y in sink]
                            for H in _base.histograms(caps,p-s-2*d):
                                vals=[v for P,v in path.items() if euler(tuple(x+y for x,y in zip(P,H)),a)]
                                if vals:
                                    w0=match(boundary+middle_rows(H,other))
                                    if w0 is not None:ans=minimum(ans,w0+min(vals))
    assert ans is not None
    return ans+shift


def literal(w):
    if len(w)<=1:return 0
    return min(sum(w[x][y] for x,y in zip((0,*R),(*R,0)))
               for R in permutations(range(1,len(w))))


def test():
    rng=Random(0xe189)
    cnt=0
    for n in range(2,8):
        for p in range(n+1):
            for a in (1,2,3):
                for _ in range(6):
                    U=tuple(sorted(rng.sample(range(n),p)))
                    own={u:rng.randrange(a) for u in U}
                    scale=1<<rng.randrange(1,137)
                    K=[[rng.randrange(-scale,scale) for v in range(n)] for i in range(a)]
                    rows=[rng.randrange(-scale,scale) for v in range(n)]
                    cols=[rng.randrange(-scale,scale) for v in range(n)]
                    w=[[rows[x]+cols[y]+K[own[x]][y] if x in own and y in own
                        else rng.randrange(-scale,scale) for y in range(n)] for x in range(n)]
                    assert solve(w,U,own,K,rows,cols)==literal(w),(n,own,K)
                    cnt+=1
    own=[0,0,1,1]; K=[[-20,-20,20,20],[20,20,-20,-20]]
    w=[[0 if i==j else K[own[i]][j] for j in range(4)] for i in range(4)]
    assert solve(w,range(4),own,K)==0 and not euler((2,0,0,2),2)
    A=Fraction(2025,4); D=Fraction(905,841)
    assert A*D**9<Fraction(249,125)**10
    print(cnt,'exact large signed tour comparisons; disconnected control; rational sub-two base')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--self-test',action='store_true')
    if p.parse_args().self_test:test()
    else:p.print_help()
