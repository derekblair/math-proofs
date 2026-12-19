"""Recognize a one-sided typed core under a vertex-deletion budget.

No core, type assignment, or fitted potentials are required as input.
"""
from itertools import combinations, permutations, product
from random import Random
from pathlib import Path
import importlib.util


def fit(w,U,ty,a):
    """Construct integer row and (type, target) potentials, or return None."""
    n=len(w)
    l=[None]*n
    R=[[None]*n for _ in range(a)]
    for i in range(a):
        src=[u for u in U if ty[u]==i]
        for x in src:
            if l[x] is not None:continue
            l[x]=0
            todo=[(True,x)]
            for isrow,u in todo:
                if isrow:
                    for v in U:
                        if u==v:continue
                        val=w[u][v]-l[u]
                        if R[i][v] is None:R[i][v]=val;todo.append((False,v))
                        elif R[i][v]!=val:return None
                else:
                    for v in src:
                        if u==v:continue
                        val=w[v][u]-R[i][u]
                        if l[v] is None:l[v]=val;todo.append((True,v))
                        elif l[v]!=val:return None
    return [0 if x is None else x for x in l],[[0 if x is None else x for x in g] for g in R]


def verify(w,U,ty,f,K):
    return all(w[x][y]==f[x]+K[ty[x]][y] for x in U for y in U if x!=y)


def recognize(w,a,m):
    n=len(w);A=tuple(range(n))
    if a<1 or m<0:raise ValueError('positive type cap, nonnegative deletion budget')
    a=min(a,max(1,n))
    need=max(0,n-m)
    if need<=2*a:
        for U in combinations(A,need):
            for seq in product(range(a),repeat=need):
                ty=dict(zip(U,seq))
                got=fit(w,U,ty,a)
                if got is not None:
                    f,K=got
                    assert verify(w,U,ty,f,K)
                    return U,ty,f,K
        return None

    for g in range(1,a+1):
        for sizes in product((1,2),repeat=g):
            for rep in permutations(A,sum(sizes)):
                groups=[]
                q=0
                for length in sizes:
                    groups.append(rep[q:q+length]);q+=length
                fixed_type={u:i for i,G in enumerate(groups) for u in G}
                mult=[i for i,G in enumerate(groups) if len(G)==2]
                if not mult:continue
                for c in A:
                    if c in fixed_type:continue
                    f=[0 if u==c else w[u][c] for u in A]
                    forced=set()
                    K=[]
                    for G in groups:
                        values=[]
                        for v in A:
                            available=[w[u][v]-f[u] for u in G if u!=v]
                            if len(available)==2 and available[0]!=available[1]:forced.add(v)
                            values.append(available[0] if available else 0)
                        K.append(values)
                    if c in forced or forced.intersection(fixed_type) or len(forced)>m:continue
                    for d in A:
                        if d==c or d in forced:continue
                        protected=set(fixed_type)|{c,d}
                        f_c=[w[c][d]-K[i][d] for i in range(g)]

                        def next_core(left,budget):
                            ty={}
                            for u in sorted(left):
                                cand=(fixed_type[u],) if u in fixed_type else mult
                                bad=[]
                                for i in cand:
                                    r=f_c[i] if u==c else f[u]
                                    v=next((v for v in sorted(left) if u!=v and w[u][v]!=r+K[i][v]),None)
                                    if v is None:
                                        ty[u]=i
                                        break
                                    bad.append(v)
                                else:
                                    if not budget:return None
                                    for v in sorted((set(bad)|{u})-protected):
                                        z=next_core(left-{v},budget-1)
                                        if z is not None:return z
                                    return None
                            ff=f.copy();ff[c]=f_c[ty[c]]
                            U=tuple(sorted(left))
                            assert verify(w,U,ty,ff,K) and len(U)>=need
                            return U,ty,ff,K

                        ans=next_core(set(A)-forced,m-len(forced))
                        if ans is not None:return ans
    return None


def recognize_fixed_types(w,types,m):
    """Use the direct at-most-four-label cycle obstructions if types are known."""
    n=len(w)
    classes={v:i for i,v in enumerate(dict.fromkeys(types))}
    ty={u:classes[types[u]] for u in range(n)}
    a=max(1,len(classes))

    def inconsistent(U):
        for x,y,z in combinations(U,3):
            if ty[x]==ty[y]==ty[z] and w[x][y]+w[y][z]+w[z][x]!=w[x][z]+w[z][y]+w[y][x]:
                return (x,y,z)
        for x,y in combinations(U,2):
            if ty[x]!=ty[y]:continue
            for z,h in combinations([v for v in U if v!=x and v!=y],2):
                if w[x][z]+w[y][h]!=w[x][h]+w[y][z]:return (x,y,z,h)
        return None

    def go(U,budget):
        S=inconsistent(U)
        if S is None:
            got=fit(w,U,ty,a)
            assert got is not None
            f,K=got
            t={x:ty[x] for x in U}
            assert verify(w,U,t,f,K)
            return U,t,f,K
        if budget:
            for v in S:
                ans=go(tuple(u for u in U if u!=v),budget-1)
                if ans is not None:return ans
        return None
    if m<0:raise ValueError('nonnegative deletion budget')
    return go(tuple(range(n)),m)


def solve_if_recognized(w,a,m):
    """Return exact tour cost for the supplied promise budget, or None."""
    z=recognize(w,a,m)
    if z is None:return None
    U,ty,f,K=z
    spec=importlib.util.spec_from_file_location(
        'typed_hybrid',Path(__file__).with_name('one-sided-hybrid-tsp.py'))
    hybrid=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(hybrid)
    return hybrid.solve(w,U,ty,K,rows=f)


def test():
    rng=Random(971811)
    runs=0
    for n in range(1,8):
        for a in (1,2):
            for t in range(12):
                scale=1<<rng.randrange(1,106)
                K=[[rng.randrange(-scale,scale) for v in range(n)] for i in range(a)]
                f=[rng.randrange(-scale,scale) for v in range(n)]
                ty=[rng.randrange(a) for v in range(n)]
                V=tuple(range(n))
                w=[[f[u]+K[ty[u]][v] for v in V] for u in V]
                if t%3==1:
                    for _ in range(n):
                        u=rng.randrange(n);v=rng.randrange(n)
                        w[u][v]+=rng.randrange(-scale,scale)
                elif t%3==2:
                    w=[[rng.randrange(-scale,scale) for v in V] for u in V]
                for m in range(min(n,2)+1):
                    need=max(0,n-m)
                    exp=any(fit(w,U,dict(zip(U,tau)),a) is not None
                            for U in combinations(V,need) for tau in product(range(a),repeat=need))
                    sol=recognize(w,a,m)
                    assert (sol is not None)==exp,(n,a,t,m,w)
                    if sol is not None:assert verify(w,*sol) and len(sol[0])>=need
                    runs+=1
    fixed=integrated=0
    for n in range(3,8):
        V=tuple(range(n));a=2
        for mode in range(12):
            ty=[rng.randrange(a) for u in V]
            K=[[rng.randrange(-20,20) for u in V] for i in range(a)]
            rows=[rng.randrange(-5,5) for u in V]
            W=[[rows[x]+K[ty[x]][y] if x<n-1 and y<n-1 else rng.randrange(-20,20)
                for y in V] for x in V]
            for m in (0,1,2):
                ex=any(fit(W,U,ty,a) is not None for U in combinations(V,n-m))
                z=recognize_fixed_types(W,ty,m)
                assert (z is not None)==ex
                if z is not None:assert verify(W,*z)
                fixed+=1
            if mode<6:
                got=solve_if_recognized(W,a,1)
                literal=min(sum(W[x][y] for x,y in zip((0,*s),(*s,0)))
                            for s in permutations(range(1,n)))
                assert got==literal
                integrated+=1
    print(runs,'unknown-type comparisons;',fixed,'known-type comparisons;',
          integrated,'literal tour optima with no supplied core or types')


if __name__=='__main__':
    test()
