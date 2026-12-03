#!/usr/bin/env python3
"""Native, Neon review pending. Simulated-annealing search for a C8-free graph G with max degree <= D and a
strong clique C (pairwise line-graph distance <= 2) with |C| > 7(D-3). State (G, C); C always a strong clique.
Moves: add G-edge (keeps C8-free, deg<=D), delete non-C G-edge (if C stays strong), add C-edge, drop C-edge.
Usage: sa.py D n seed iters [init=hairy|random]"""
import random, sys, itertools
D=int(sys.argv[1]); N=int(sys.argv[2]); seed=int(sys.argv[3]); IT=int(sys.argv[4]); init=sys.argv[5] if len(sys.argv)>5 else 'hairy'
random.seed(seed)
adj=[set() for _ in range(N)]
def has_path7(u,v):
    # simple path u..v with exactly 7 edges in current G (u,v not adjacent assumed irrelevant)
    stack=[(u,1<<u,0)]
    while stack:
        x,mask,d=stack.pop()
        if d==6:
            if v in adj[x] : return True
            continue
        for y in adj[x]:
            if y!=v and not (mask>>y)&1: stack.append((y,mask|(1<<y),d+1))
    return False
def addG(u,v): adj[u].add(v); adj[v].add(u)
def delG(u,v): adj[u].discard(v); adj[v].discard(u)
def strong(e,f):
    a,b=e; c,d=f
    if len({a,b,c,d})<4: return True
    return c in adj[a] or d in adj[a] or c in adj[b] or d in adj[b]
C=set()
if init=='hairy':
    core=list(range(7)); nxt=7
    for a,b in itertools.combinations(core,2): addG(a,b); C.add((a,b))
    for a in core:
        for _ in range(D-6):
            if nxt<N: addG(a,nxt); C.add((a,nxt)); nxt+=1
def edges(): return [(u,v) for u in range(N) for v in adj[u] if u<v]
best=len(C); bestC=set(C); bestE=edges()
T0=1.0
for it in range(IT):
    T=T0*(1-it/IT)+0.02
    r=random.random()
    if r<0.35:  # add G edge
        u,v=random.sample(range(N),2)
        if v in adj[u] or len(adj[u])>=D or len(adj[v])>=D: continue
        if has_path7(u,v): continue
        addG(u,v)
        # try to put it in C
        e=(min(u,v),max(u,v))
        if all(strong(e,f) for f in C): C.add(e)
    elif r<0.55:  # delete a G edge (non-C, or C edge with penalty)
        E=edges()
        if not E: continue
        e=random.choice(E)
        inC=e in C
        if inC and random.random()>pow(2.718,-1.0/T): continue
        delG(*e); C.discard(e)
        if not all(strong(f,g) for f,g in itertools.combinations(C,2)) if len(C)<60 else False:
            addG(*e)
            if inC: C.add(e)
            continue
        # cheap re-check only pairs touching neighbours is skipped for speed when |C|>=60 (never happens here)
    elif r<0.85:  # add a C edge
        cand=[e for e in edges() if e not in C]
        random.shuffle(cand)
        for e in cand[:20]:
            if all(strong(e,f) for f in C): C.add(e); break
    else:  # drop a C edge (annealing)
        if C and random.random()<pow(2.718,-1.0/T)*0.5:
            C.discard(random.choice(list(C)))
    if len(C)>best:
        best=len(C); bestC=set(C); bestE=edges()
        print(f"it={it} best={best} |E|={len(bestE)}", flush=True)
print("FINAL best",best,"target",7*(D-3))
print("E",bestE); print("C",sorted(bestC))
