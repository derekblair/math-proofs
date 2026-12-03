#!/usr/bin/env python3
"""Check real literal p=7 phase-line obstructions and exact abstract bound.

The generic local theorem is stated in AFFINE-PHASE-LINES.md. This replay
does not assume generator output, contracted paths, or a satisfied phase
matrix. Positive samples are checked on actual 238-vertex lifted graphs.
"""
from itertools import combinations
from pathlib import Path
import sys
from shape_replay import graph

P=7
W=(1,1,2,2,1,29)
G=(1,1,5)
def tr(u,t):return P*(u//P)+(u+t)%P
def edge(u,v):return tuple(sorted((u,v)))
def coords(o,e):
    a,b,z=o;u,v=e
    assert u//P==a and v//P==b and (u+z)%P==v%P
    return u%P

def parse(line):
    tokens=line.split('|')
    abc=list(map(int,tokens[0].split())); assert len(abc)==9
    Q=tuple(tuple(abc[i:i+3])for i in (0,3,6))
    a,b=map(int,tokens[1].split())
    rows=[]
    for item in tokens[2:]:
        u,v,w,k,*C=map(int,item.split())
        assert len(C)==k
        rows.append(((u,v,w),C))
    return Q,a,b,rows

def check(line):
    Q,a,b,rows=parse(line)
    assert len({x for s,t,_ in Q for x in (s,t)})==6
    assert all(4<=s<t<34 and 0<=d<P for s,t,d in Q)
    assert a not in (0,1) and 0<a<P and 0<=b<P
    assert {q for q,_ in rows}=={(0,x,(a*x+b)%P)for x in range(P)}
    assert len(rows)==P
    E=graph(W,list(G),Q)
    cycles=set()
    for (u,v,w),C in rows:
        for r in range(P):
            D=[tr(z,r) for z in C]
            assert len(D) in (4,8,16,32) and len(D)==len(set(D))
            assert all(0<=d<238 for d in D)
            edges=frozenset(edge(i,j)for i,j in zip(D,D[1:]+D[:1]))
            assert edges not in cycles;cycles.add(edges)
            want=dict(zip(Q,((u+r)%P,(v+r)%P,(w+r)%P)))
            got={o:[] for o in Q}
            for e in edges:
                term=E[e]
                if term is not None:got[term].append(coords(term,e))
            assert got=={o:[d]for o,d in want.items()}
    assert len(cycles)==49
    return Q,a,b

def exact_bound(a,b):
    # Any alive pair of A/B edges supplies a unique required C deletion.
    # Enumerate all nonempty survivor subsets in A and B. A retained C
    # edge is allowed iff it lies outside the forced sumset.
    best=3*P+1; feasible=0; witness=None
    for A in range(1,1<<P):
        for B in range(1,1<<P):
            required=0
            for u in range(P):
                if A>>u&1:
                    for v in range(P):
                        if B>>v&1:required|=1<<(((1-a)*u+a*v+b)%P)
            if required==(1<<P)-1:continue
            feasible+=1
            need=2*P-A.bit_count()-B.bit_count()+required.bit_count()
            if need<best:best=need;witness=(A,B,required)
    assert best==2*P-1
    return feasible,witness

def pair_phases(Q):
    # Enumerate paths of lengths k-1 for all target k through a fixed
    # first matching edge, ignoring the designated closing edge itself.
    # Every cycle using exactly one edge of each selected orbit translates
    # to a unique normalised second-edge phase.
    E=graph(W,list(G),Q)
    nbr=[[]for _ in range(238)]
    for (a,b),o in E.items():
        nbr[a].append((b,o));nbr[b].append((a,o))
    a,b,s=Q[0];u=P*a;v=P*b+s
    phases=set()
    def dfs(x,n,seen,phase):
        for y,o in nbr[x]:
            if o==Q[0]:continue
            r=phase
            if o==Q[1]:
                if r>=0:continue
                r=coords(o,edge(x,y))
            if y==v:
                if r>=0 and n+2 in (4,8,16,32):phases.add(r)
            elif n<30 and not seen>>y&1:
                dfs(y,n+1,seen|1<<y,r)
    dfs(u,0,1<<u,-1)
    return sorted(phases)

if __name__=='__main__':
    path=Path(sys.argv[1])
    seen=set(); patterns=set(); first=None
    for l in path.read_text().splitlines():
        Q,a,b=check(l)
        assert Q not in seen;seen.add(Q);patterns.add((a,b))
        if first is None:first=Q
    print(f'verified {len(seen)} affine-line supports / {49*len(seen)} literal cycles',flush=True)
    for a,b in sorted(patterns):
        legal,models=exact_bound(a,b)
        print('affine parameters',a,b,'exact 13, full-orbit-free nonempty A/B pairs',legal,
              'example survivor masks A/B and C-deletion mask',*models,flush=True)
    if len(sys.argv)>2 and sys.argv[2]=='--first-no-pairs':
        for Q in combinations(first,2):
            phases=pair_phases(Q)
            assert len(phases)<=1
            print('first support: exact binary relative phases',Q,phases,flush=True)
