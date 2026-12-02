#!/usr/bin/env python3
"""Independent exhaustive small-order, exact signed-winding and infinite witness checks."""
from itertools import combinations
from math import gcd
import argparse

RED = (-1, 0)
BLUE = (1, 2)
TYPES = tuple(combinations(RED + BLUE, 2))

def base(m):
    return {(i, (i + r) % m) for i in range(m) for r in RED}

def components(m, edges):
    g = [[] for _ in range(2*m)]
    for i,j in edges:
        g[i].append(m+j)
        g[m+j].append(i)
    assert set(map(len,g)) == {2}
    seen = set()
    c = 0
    for i in range(2*m):
        if i in seen:
            continue
        c += 1
        seen.add(i)
        stack = [i]
        while stack:
            for j in g[stack.pop()]:
                if j not in seen:
                    seen.add(j)
                    stack.append(j)
    return c

def exchange(m, red, blue):
    k = len(red)
    assert len(blue) == k
    i = 0
    remove = set()
    add = set()
    for j in range(k):
        i2 = i + blue[j] - red[(j+1) % k]
        assert i < i2 <= m
        add.add((i, (i+blue[j]) % m))
        remove.add((i2 % m, (i+blue[j]) % m))
        i = i2
    assert i == m and len(remove) == len(add) == k
    c = base(m)
    assert remove <= c and c.isdisjoint(add)
    return (c - remove) | add

def witness(m):
    k = (m+2)//3
    b = [2]*(m-2*k) + [1]*(3*k-m)
    assert components(m,exchange(m,[-1]*k,b)) == k
    k = m//2
    b = [2]*k
    if m % 2 == 0:
        b[0] = 1
    assert components(m,exchange(m,[-1]+[0]*(k-1),b)) == 1

def brute(m):
    # Each left vertex chooses any two actual edges. Right degree-two
    # constraints and early last-available tests reject precisely dead prefixes.
    rr = [0]*m
    ends = [max((j-r)%m for r in RED+BLUE) for j in range(m)]
    slots = [[j for j in range(m) if ends[j] == i] for i in range(m)]
    e = []
    ways = ham = 0
    small_f = small_h = 2*m+1
    depth_counts = {}
    def go(i, diff, wind, removed_negative):
        nonlocal ways, ham, small_f, small_h
        if i == m:
            ways += 1
            if diff == 0:
                assert wind == 0 and components(m,e) == 1
                ham += 1
                return
            assert wind % m == 0 and 0 < wind <= 3*diff
            c = components(m,e)
            if wind == m:
                assert c == (removed_negative or gcd(diff,2)), (m,diff,c,e)
            if c == 1:
                ham += 1
                small_h = min(small_h,diff)
            small_f = min(small_f,diff)
            depth_counts[wind//m] = depth_counts.get(wind//m,0)+1
            return
        for r,s in TYPES:
            x,y = (i+r)%m,(i+s)%m
            if rr[x] == 2 or rr[y] == 2:
                continue
            rr[x] += 1; rr[y] += 1
            if all(rr[j] == 2 for j in slots[i]):
                e.extend(((i,x),(i,y)))
                go(i+1,diff+(r>0)+(s>0),wind+r+s+1,
                   removed_negative+(-1 not in (r,s)))
                del e[-2:]
            rr[x] -= 1; rr[y] -= 1
    go(0,0,0,0)
    assert (small_f,small_h) == ((m+2)//3,m//2), (m,small_f,small_h)
    return m, ways, ham, small_f, small_h, depth_counts

if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--brute-to',type=int,default=10)
    arg=p.parse_args()
    for m in range(4,1025):
        witness(m)
    for m in range(4,arg.brute_to+1):
        print(*brute(m),flush=True)
