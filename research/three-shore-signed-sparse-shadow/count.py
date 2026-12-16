from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import factorial

@cache
def parts(n):
    if n==0: return ((),)
    return tuple(y for p in parts(n-1) for y in
        (p+((n-1,),),)+tuple(p[:i]+(b+(n-1,),)+p[i+1:] for i,b in enumerate(p)))

def add_poly(a,b):
    return Counter({k: a[k]+b[k] for k in a.keys()|b.keys() if a[k]+b[k]})

def sparse_poly(k, height, edges, induced, partition, typ):
    polys=[]
    for block in partition:
        acc=Counter()
        for c in range(k):
            poly=Counter({0:1})
            for j,bits in enumerate(typ):
                # Opposed constraints on this block vanish for each Boolean row.
                values={int((i,j) in edges) for i in block if induced or (i,j) in edges}
                if not values: continue
                if len(values)>1: poly=Counter(); break
                req=next(iter(values)); b=(bits>>c)&1
                u=int(req==b)
                poly=add_poly(Counter({m:z*u for m,z in poly.items()}),
                              Counter({m|(1<<j):z*(1-2*u) for m,z in poly.items()}))
            for mask,z in poly.items(): acc[c,mask]+=z
        polys.append(tuple((cm,z) for cm,z in acc.items() if z))
    return polys

def contract(domain, atom, shadows):
    q=len(domain)
    fac={}
    for c,S in atom:
        J=tuple(i for i in range(q) if S>>i&1)
        fac.setdefault(J,[]).append(c)
    def f(J,Vs):
        key=tuple(sorted(Vs))
        z=1
        for c in fac.get(J,()):
            z*=shadows[c][key]
        return z
    z0=f((),())
    if not z0:return 0
    if q<=1:
        return z0*(sum(f((0,),(x,)) for x in domain[0]) if q else 1)
    def fin(x):
        z=1
        for j,u in enumerate(x):z*=f((j,),(u,))
        for J in pairs: z*=f(J,tuple(x[j] for j in J))
        return z
    pairs=sorted(J for J in fac if len(J)==2)
    if q==3 and (0,1,2) in fac:
        d=tuple(map(set,domain)); c=fac[0,1,2][0]
        return z0*sum(f((0,1,2),Vs)*fin(Vs)
            for tri in shadows[c] if len(tri)==3 for Vs in permutations(tri)
            if all(x in D for x,D in zip(Vs,d)))
    def pair_items(J):
        c=fac[J][0]; i,j=J; di=set(domain[i]);dj=set(domain[j])
        for key in shadows[c]:
            if len(key)!=2: continue
            x,y=key
            for a,b in ((x,y),(y,x)):
                if a in di and b in dj:
                    w=f(J,(a,b))
                    if w:yield a,b,w
    unary=[{x:f((i,),(x,)) for x in D} for i,D in enumerate(domain)]
    if not pairs:
        ans=0
        for P in parts(q):
            total=1
            for B in P:
                Z=set(unary[B[0]]).intersection(*(unary[j] for j in B[1:]))
                total*=((-1)**(len(B)-1)*factorial(len(B)-1))*sum(pm(unary[j][x] for j in B) for x in Z)
            ans+=total
        return z0*ans
    if len(pairs)==1:
        i,j=pairs[0]
        k=({0,1,2}-{i,j}).pop()
        s=sum(unary[k].values()) if q==3 else 1
        return z0*sum(w*unary[i][a]*unary[j][b]*(s-unary[k].get(a,0)-unary[k].get(b,0) if q==3 else s)
                      for a,b,w in pair_items((i,j)))
    if len(pairs)==2:
        centre=next(iter(set(pairs[0])&set(pairs[1])))
        arm1,arm2=sorted({0,1,2}-{centre})
        AR=[]
        for j in (arm1,arm2):
            Y={}
            J=tuple(sorted((centre,j)))
            for x,y,w in pair_items(J):
                a,b=(x,y) if centre<j else (y,x)
                Y.setdefault(a,{})[b]=w*unary[j][b]
            AR.append(Y)
        A,B=AR
        return z0*sum(unary[centre][u]*(sum(A[u].values())*sum(B[u].values())-
                   sum(v*B[u].get(x,0) for x,v in A[u].items())) for u in A.keys()&B.keys())
    # For controls this is a literal sparse weighted triangle loop, not the fast backend.
    E={(i,j):{(a,b):w for a,b,w in pair_items((i,j))} for i,j in pairs}
    C={}
    for (x,y),w in E[1,2].items(): C.setdefault(x,{})[y]=w
    return z0*sum(a*b*c*unary[0][x]*unary[1][y]*unary[2][z]
        for (x,y),a in E[0,1].items() for z,b in C.get(y,{}).items()
        if (c:=E[0,2].get((x,z),0)))

def pm(it):
    t=1
    for v in it:t*=v
    return t

def count(k, types, left, a, b, edges, induced):
    shadows=[Counter() for _ in range(k)]
    for c,D in left:
        for length in range(0,min(3,len(D))+1):
            shadows[c].update(combinations(sorted(D),length))
    bits={t:tuple(x for x,u in enumerate(types) if u==t) for t in set(types)}
    ans=0
    for typ in product(bits,repeat=b):
        dom=[bits[t] for t in typ]
        for P in parts(a):
            mub=pm((-1)**(len(B)-1)*factorial(len(B)-1) for B in P)
            polys=sparse_poly(k,a,edges,induced,P,typ)
            for factors in product(*polys):
                coeff=mub*pm(z for _,z in factors)
                ans+=coeff*contract(dom,[cm for cm,z in factors],shadows)
    return ans

def brute(types,left,a,b,edges,induced):
    A=[{x for x,t in enumerate(types) if (t>>c&1)^(x in D)} for c,D in left]
    return sum(all(((x[j] in A[l[i]])==((i,j) in edges))
                   for i in range(a) for j in range(b) if induced or (i,j) in edges)
               for l in permutations(range(len(A)),a) for x in permutations(range(len(types)),b))
