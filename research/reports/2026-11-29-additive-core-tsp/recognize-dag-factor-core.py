"""Locate a bounded-depth cheap-overlay core given global min-plus factors."""
from itertools import combinations,permutations
from pathlib import Path
from random import Random
import importlib.util


def recognize(w,F,K,L,m,rows=None,cols=None):
    n=len(w); a=len(K)
    if L<0 or m<0:raise ValueError('nonnegative depth and deletion budget')
    L=min(L,max(n-1,0))
    rows=[0]*n if rows is None else rows
    cols=[0]*n if cols is None else cols
    upper=[]; cheap={}
    for u in range(n):
        for v in range(n):
            if u==v:continue
            val=w[u][v]-rows[u]-cols[v]
            base=min((F[u][i]+K[i][v] for i in range(a)
                      if F[u][i] is not None and K[i][v] is not None),default=None)
            if base is not None and val>base:upper.append((u,v))
            if base is None or val<base:cheap[u,v]=val

    def search(S,k):
        hit=next(((u,v) for u,v in upper if u in S and v in S),None)
        if hit is None:
            E={e:v for e,v in cheap.items() if e[0] in S and e[1] in S}
            paths={u:(u,) for u in S}
            for _ in range(L+1):
                paths={v:paths[u]+(v,) for u,v in E if u in paths}
                if not paths:return tuple(sorted(S)),E
            hit=next(iter(paths.values()))
        if k:
            for v in sorted(set(hit)):
                z=search(S-{v},k-1)
                if z is not None:return z
        return None
    return search(set(range(n)),m)


def solve_if_recognized(w,F,K,L,m,rows=None,cols=None):
    z=recognize(w,F,K,L,m,rows,cols)
    if z is None:return None
    U,E=z
    sp=importlib.util.spec_from_file_location('dag_factor_core',Path(__file__).with_name('minplus-dag-core-tsp.py'))
    mod=importlib.util.module_from_spec(sp)
    sp.loader.exec_module(mod)
    return mod.solve(w,U,F,K,E,rows,cols)


def test():
    rng=Random(0x189b0)
    tests=full=0
    for n in range(2,8):
        V=tuple(range(n))
        for seed in range(16):
            a=2
            F=[[rng.randrange(-30,31) if i==0 or seed%2 else None for i in range(a)] for u in V]
            K=[[rng.randrange(-30,31) for u in V] for i in range(a)]
            G=[[min(F[u][i]+K[i][v] for i in range(a) if F[u][i] is not None)
                for v in V] for u in V]
            W=[[G[u][v]+(rng.randrange(-20,21) if rng.random()<.3 and seed%3==1
                         else -rng.randrange(1,21) if u<v and rng.random()<.45 else 0)
                for v in V] for u in V]
            def valid(S,L):
                if any(W[u][v]>G[u][v] for u in S for v in S if u!=v):return False
                out={u:[v for v in S if u!=v and W[u][v]<G[u][v]] for u in S}
                def depth(u,P,k):
                    if u in P or k>L:return False
                    return all(depth(v,P|{u},k+1) for v in out[u])
                return all(depth(u,set(),0) for u in S)
            for L in (0,1,3,10**9):
                for m in (0,1,2):
                    ans=recognize(W,F,K,L,m)
                    expected=any(valid(S,L) for S in combinations(V,n-m))
                    assert (ans is not None)==expected,(n,seed,L,m)
                    if ans is not None:assert valid(ans[0],L) and len(ans[0])>=n-m
                    tests+=1
            if seed%3==0:
                got=solve_if_recognized(W,F,K,n,0)
                want=min(sum(W[u][v] for u,v in zip((0,*P),(*P,0)))
                         for P in permutations(V[1:]))
                assert got==want
                full+=1
    assert recognize([[0,0],[0,0]],[[None],[None]],[[0,0]],1,0) is None
    assert recognize([[0,0],[0,0]],[[None],[None]],[[0,0]],1,1) is not None
    for n in range(3,8):
        V=tuple(range(n));U=V[:-1]
        F=[[0] for u in V];K=[[0 for u in V]]
        for rep in range(5):
            w=[[(-rng.randrange(1,50) if u in U and v in U and u%2==0 and v%2==1 else 0)
                if u in U and v in U else rng.randrange(-100,100) for v in V] for u in V]
            w[n-1][0]=50
            z=recognize(w,F,K,1,1)
            assert z is not None and len(z[0])==n-1
            got=solve_if_recognized(w,F,K,1,1)
            ex=min(sum(w[u][v] for u,v in zip((0,*P),(*P,0))) for P in permutations(V[1:]))
            assert got==ex
            full+=1
    print(tests,'literal subset/depth checks;',full,'composed literal tour optima; infinite-factor controls')


if __name__=='__main__':
    test()
