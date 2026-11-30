"""Differential check: literal ordinary NFAs vs exact matrix-valued trees."""
from collections import Counter, defaultdict
from itertools import combinations, product
from functools import cache
from random import Random
from rational import Build, count, code, encode, parse, build_tree

def symbol_nfa(r, p, A):
    class Marked(Build):
        def __init__(self):
            super().__init__()
            self.special = set()
        def scale(self, x, m):
            assert m == 2
            a, _ = result = super().scale(x,m)
            self.special.add((a,x[0]))
            return result
    src = Marked()
    parent = src.union(src.marked(r,set(S)) for S in combinations(range(1,r+1),p))
    d = len(A)
    B = Build()
    X = {(u,i): B.fresh() for u in range(src.n) for i in range(d)}
    start, end = B.fresh(), B.fresh()
    for i in range(d):
        B.e[start][X[parent[0],i]] = 1
        B.e[X[parent[1],i]][end] = 1
    for u, edges in src.e.items():
        for v,w in edges.items():
            if (u,v) in src.special:
                assert w == 2
                for i,j in product(range(d),repeat=2):
                    if A[i][j]:
                        B.e[X[u,i]][X[v,j]] = A[i][j]
            else:
                for i in range(d):
                    B.e[X[u,i]][X[v,i]] = w
    for (u,a), edges in src.t.items():
        for v,w in edges.items():
            for i in range(d):
                B.t[X[u,i],a][X[v,i]] = w
    s,f,E = B.finish((start,end),r)
    copies = defaultdict(lambda:1)
    for out in E.values():
        for v,w in out.items():
            copies[v] = max(copies[v],w)
    D = defaultdict(set)
    for (u,a), out in E.items():
        bits = code(a)
        for i in range(copies[u]):
            old = (u,i,())
            for j, bit in enumerate(bits[:-1],1):
                new = (u,i,bits[:j])
                D[old,bit].add(new)
                old = new
            D[old,bits[-1]].update((v,j,()) for v,w in out.items() for j in range(w))
    return (s,0,()), {(f,i,()) for i in range(copies[f])}, D

def clock(core,L):
    start, accept, edges = core
    E = defaultdict(set)
    F = {(0,u,()) for u in accept}
    for (u,bit), vs in edges.items():
        z = (0,u,())
        for t in range(1,L):
            E[z,bit if t == 1 else 0].add((1,u,(bit,t)))
            z = (1,u,(bit,t))
        E[z,bit if L == 1 else 0].update((0,v,()) for v in vs)
    for u in accept:
        prev = (0,u,())
        for t in range(1,L):
            dest = (2,u,t)
            E[prev,0].add(dest)
            F.add(dest)
            prev = dest
    return (0,start,()), F, E

def ordinary_count(core,w):
    s, F, E = core
    return count((s,F,{k:tuple((v,1) for v in vs) for k,vs in E.items()}),w)

def mul(A,B):
    return tuple(tuple(sum(a*b for a,b in zip(row,col)) for col in zip(*B)) for row in A)
def add(A,B):
    return tuple(tuple(a+b for a,b in zip(x,y)) for x,y in zip(A,B))
def evaluate(T,h,S,A):
    if not S:
        return A
    parts=iter(evaluate(U,h-1,S-{h},A) for U in T)
    result=next(parts)
    op=mul if h in S else add
    for part in parts:
        result=op(result,part)
    return result

def main():
    rng = Random(1092)
    matrices=(((2,),),((1,1),(1,0)),((0,3),(1,0)),((2,1),(0,3)))
    controls=malformed=0
    for r in (2,3,4):
      for p in range(1,r):
        masks = tuple(map(set,combinations(range(1,r+1),p)))
        for A in matrices:
          N = symbol_nfa(r,p,A)
          clocks = {L:clock(N,L) for L in (1,2,4)}
          def verify(word,L,expected):
              s,F,E=clocks[L]
              return count((s,F,tables[L]),word)==expected
          tables = {L:{k:tuple((v,1) for v in vs) for k,vs in C[2].items()} for L,C in clocks.items()}
          for _ in range(18):
            w=build_tree(r,lambda:rng.randint(1,2),lambda:rng.randint(1,4))
            T=parse(w,r); bits=encode(w)
            expected=sum(sum(map(sum,evaluate(T,r,S,A))) for S in masks)
            for L in clocks:
              stretch=tuple(i for b in bits for i in (b,)+(0,)*(L-1))
              for j in range(L):
                assert verify(stretch+(0,)*j,L,expected)
                controls+=1
              if L>1:
                assert verify((stretch[0],1)+stretch[2:],L,0)
                assert verify(stretch+(1,),L,0)
                malformed+=2
    print(f"{controls} exact counts for valid words; {malformed} rejection controls")

if __name__=='__main__':
    main()
