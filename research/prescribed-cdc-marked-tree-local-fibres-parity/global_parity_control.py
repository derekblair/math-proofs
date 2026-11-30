#!/usr/bin/env python3
"""Literal exhaustive binaries for sparse global forced-edge claims."""
from collections import defaultdict
from itertools import combinations
from random import Random


def tree(rng, ports, k):
    e = [(0, 1), (0, 2), (0, 3)]
    L = [1, 2, 3]
    n = 4
    while len(L) < ports:
        q = rng.randrange(len(e))
        x, y = e[q]
        e[q] = (x, n)
        e.extend([(n, y), (n, n+1)])
        L.append(n+1)
        n += 2
    rng.shuffle(L)
    label = {v: i % k for i, v in enumerate(L)}
    adj = [[] for i in range(n)]
    for j,(x,y) in enumerate(e):
        adj[x].append((y,j))
        adj[y].append((x,j))
    return e, label, adj


def all_cuts(e, label, n, k):
    I = [v for v in range(n) if v not in label]
    out = defaultdict(set)
    for m in range(1,1<<(k-1)):
        L = sum(1 << v for v, g in label.items() if m >> g & 1)
        for i in range(1 << len(I)):
            S = L | sum(1 << v for j,v in enumerate(I) if i>>j&1)
            F = sum(1<<j for j,(x,y) in enumerate(e) if (S>>x ^ S>>y)&1)
            out[F].add(m)
    return out


def allowed(e, label, adj):
    n=len(adj)
    I=[v for v in range(n) if v not in label]
    masks=defaultdict(list)
    M=(1<<len(e))-1
    def walk(done, banned):
        for p in I:
            if not (done>>p&1):
                break
        else:
            s=M^banned
            b=0
            for v,g in label.items():
                if s>>adj[v][0][1]&1:
                    b^=1<<g
            masks[b].append(s)
            return
        for v, j in adj[p]:
            if not (done>>v&1):
                walk(done | (1<<p) | (1<<v), banned | (1<<j))
    walk(0,0)
    return masks


def main():
    rng=Random(592009)
    count=defaultdict(int)
    done=0
    for z in range(1000):
        k=2+(z%2)
        e,l,a=tree(rng,k*4,k)
        cuts=all_cuts(e,l,len(a),k)
        bound=min(x.bit_count() for x in cuts)
        if bound<3:
            continue
        bit=allowed(e,l,a)
        fs=[sum(1<<j for _,j in n) for n in a if len(n)==3]
        for p in range(1<<k):
            if p.bit_count()%2:
                continue
            for sz in range(5 if bound==4 else 3):
                for ids in combinations(range(len(e)),sz):
                    F=sum(1<<i for i in ids)
                    if sz==4 and len({v for i in ids for v in e[i]})!=8:
                        continue
                    want=(F not in fs if sz==3 else True)
                    if sz==4 and any((p&m).bit_count()%2 for m in cuts[F]):
                        want=False
                    got=any(S&F==F for S in bit[p])
                    assert got==want,(e,l,a,bound,p,ids,want)
                    count[(bound,sz,want)]+=1
        done+=1
        if done==80:
            break
    assert done==80 and any(k==(4,4,False) and n>0 for k,n in count.items())
    print('literal robust trees',done)
    for (bound,sz,want),n in sorted(count.items()):
        print(bound,sz,want,n)

if __name__=='__main__':
    main()
