from itertools import permutations, combinations, product
from random import Random

P = list(permutations(range(3)))
pairs = list(combinations(range(3), 2))
D = {4, 8, 16, 32}
def formula(b):
    return all(any(b[i][p[i]] for i in range(3)) for p in P)
for bits in product((0,1), repeat=9):
    b=[bits[3*i:3*i+3] for i in range(3)]
    assert formula(b) == any(all(b[i][j] for i in rows for j in cols)
       for r in (1,2,3) for rows in combinations(range(3),r) for cols in combinations(range(3),4-r))
symcount=0
for ab, ac, bc, cc in product((0,1), repeat=4):
    assert formula([[1,ab,ac],[ab,1,bc],[ac,bc,cc]]) == bool((ab or cc) and (ab or ac or bc))
    symcount+=1

def nxt(g,u,seen):
    return (v for v in g[u] if v not in seen)
def paths(g,a,b):
    def walk(u,seen):
        if u==b:
            yield len(seen)
        else:
            for v in nxt(g,u,seen):
                yield from walk(v,seen|{v})
    return set(walk(a,{a}))
def dyadic(g):
    for a in range(len(g)):
        def walk(u,seen):
            if len(seen) in D and a in g[u]:
                return True
            return any(walk(v,seen|{v}) for v in nxt(g,u,seen) if v>a)
        if walk(a,{a}):
            return True
    return False
def fixture(r):
    n=r.randrange(3,8)
    g=[set() for _ in range(n)]
    for i in range(1,n):
        j=r.randrange(i)
        g[i].add(j)
        g[j].add(i)
    extra=list((i,j) for i,j in combinations(range(n),2) if j not in g[i])
    r.shuffle(extra)
    for i,j in extra[:r.randrange(min(4,len(extra))+1)]:
        g[i].add(j)
        g[j].add(i)
        if dyadic(g):
            g[i].remove(j)
            g[j].remove(i)
    return g,r.sample(range(n),3)
r=Random(23303)
seen=set()
for _ in range(240):
    g,s=fixture(r)
    h,t=fixture(r)
    n=len(g)
    A=[paths(g,s[i],s[j]) for i,j in pairs]
    B=[paths(h,t[i],t[j]) for i,j in pairs]
    for p in P:
        w=[set(x) for x in g]+[{j+n for j in x} for x in h]
        for i in range(3):
            u,v=s[i],t[p[i]]+n
            w[u].add(v)
            w[v].add(u)
        expected=any(x+y in D for k,(i,j) in enumerate(pairs)
                     for x in A[k] for y in B[pairs.index(tuple(sorted((p[i],p[j]))))])
        assert dyadic(w)==expected
        seen.add(expected)
assert seen=={True,False}
print('512 Hall matrices; 16 symmetric matrices; 1,440 literal joins, hits and misses')
