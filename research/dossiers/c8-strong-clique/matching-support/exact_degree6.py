"""Straight-line DFS model for a kernel checker; uses no pairwise pruning."""
import json
import sys
from pathlib import Path

def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low

def adds_bridge(g, A, T, B, U):
    return any(x != y and not (g[x] >> y & 1 or B >> x & 1 or A >> y & 1)
               for x in bits(T) for y in bits(U))

def obstructions(g, vertices, degree):
    n = len(g)
    rows = list(g) + [A for A,T in vertices]
    for i,(A,T) in enumerate(vertices):
        for x in bits(A):
            rows[x] |= 1 << (n+i)
        for j,(B,U) in enumerate(vertices[:i]):
            if adds_bridge(g,A,T,B,U):
                rows[n+i] |= 1 << (n+j)
                rows[n+j] |= 1 << (n+i)
    if any(row.bit_count() > degree for row in rows):
        return True
    for root in range(len(rows)-7):
        def has_path(x, others, d):
            if d == 7:
                return bool(rows[x] >> root & 1)
            return any(has_path(y, others ^ (1 << y), d+1) for y in bits(others & rows[x]))
        if has_path(root, ((1<<len(rows))-1)^((1<<(root+1))-1), 0):
            return True
    return False

def solve(g, masks, degree, inside_bound):
    caps = [degree-row.bit_count() for row in g]
    variants = [(A,T) for A,H in masks if all(caps[i] > 0 for i in bits(A))
                for T in range(1,H+1) if not T & ~H]
    variants.sort(key=lambda x:(-x[1].bit_count(),x[0].bit_count(),x[0],x[1]))
    calls = 0
    def possible(todo, room, needed, chosen):
        nonlocal calls
        calls += 1
        if obstructions(g, chosen, degree):
            return False
        if needed <= 0:
            return True
        roots = 0
        for A,T in todo:
            roots |= T
        if sum(room[i] for i in bits(roots)) < needed:
            return False
        A,T = todo[0]
        count = min(room[i] for i in bits(A))
        for q in range(count, -1, -1):
            new_room = [d-q*(A >> i & 1) for i,d in enumerate(room)]
            rest = [(B,U) for B,U in todo[1:] if all(new_room[i] > 0 for i in bits(B))]
            if possible(rest, new_room, needed-q*T.bit_count(), chosen+[(A,T)]*q):
                return True
        return False
    res = possible(variants, caps, 24-inside_bound, [])
    return res,calls

for k in map(int,sys.argv[1:]):
    rows = Path(f'c8supportInside{k}.data').read_text().splitlines()
    residual = json.loads(Path(f'c8supportTypes{k}.rem').read_text())
    tests = calls = failures = 0
    for row,domain,*_ in residual:
        g,masks = rows[row].split(';')
        _,upper,*g = g.split()
        g = list(map(int,g))
        masks = [tuple(map(int,s.split(':'))) for s in masks.split()]
        masks = [masks[i] for i in bits(domain)]
        assert len(g)==2*k and all(r.bit_count() <= 6 for r in g)
        found, explored = solve(g,masks,6,int(upper))
        tests += 1
        calls += explored
        failures += found
        if found:
            print('SURV',k,row,domain,6,flush=True)
    print(k, tests,calls,failures,flush=True)
