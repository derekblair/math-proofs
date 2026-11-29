from math import factorial
from collections import Counter
from width import parts,canon
from engine import mult,mv,diag,edgevalue,crt_scale,recover_tree,product_tree
from gram_rank import primes

# Classify once by exact canonically relabelled pattern edge support.
ent=[
 ('triangle',3,((0,1),(0,2),(1,2))),
 ('diamond',4,((0,2),(0,3),(1,2),(1,3),(2,3))),
 ('paw',4,((0,3),(1,2),(1,3),(2,3))),
 ('pentagon',5,((0,1),(0,2),(1,3),(2,4),(3,4))),
 ('theta123',5,((0,1),(0,3),(1,4),(2,3),(2,4),(3,4))),
 ('triangle_longtail',5,((0,1),(1,4),(2,3),(2,4),(3,4))),
 ('book',5,((0,3),(0,4),(1,3),(1,4),(2,3),(2,4),(3,4))),
 ('triangle_distinctleaves',5,((0,3),(1,4),(2,3),(2,4),(3,4))),
 ('triangle_sameleaves',5,((0,4),(1,4),(2,3),(2,4),(3,4))),
 ('triangle_square',6,((0,1),(0,2),(1,5),(2,5),(3,4),(3,5),(4,5))),
 ('pentagon_leaf',6,((0,5),(1,2),(1,3),(2,4),(3,5),(4,5))),
 ('heptagon',7,((0,1),(0,2),(1,3),(2,4),(3,5),(4,6),(5,6))),
]
ids={(n,e):name for name,n,e in ent}
def coefficients():
    C=Counter()
    for P in parts(7):
        a={i:j for j,B in enumerate(P) for i in B}
        E={tuple(sorted((a[i],a[(i+1)%7]))) for i in range(7)}
        if any(a==b for a,b in E):continue
        name=ids[len(P),canon(len(P),E)]
        a=1
        for B in P:a*=(-1)**(len(B)-1)*factorial(len(B)-1)
        C[name]+=a
    assert set(C)=={p[0] for p in ent}
    return dict(C)

def stats(G,A,M):
    B=mult(A,A,M);C=mult(B,A,M);D=mult(B,B,M);E=mult(C,B,M);F=mult(E,B,M)
    t,s,p,h=map(diag,(C,D,E,F))
    d=[len(N) for N in G]; w=mv(A,d,M)
    r={
      'triangle':sum(t), 'paw':sum(x*y for x,y in zip(d,t)),
      'pentagon':sum(p), 'heptagon':sum(h),
      'triangle_longtail':sum(x*y for x,y in zip(w,t)),
      'triangle_sameleaves':sum(x*x*y for x,y in zip(d,t)),
      'triangle_square':sum(x*y for x,y in zip(t,s)),
      'pentagon_leaf':sum(x*y for x,y in zip(d,p)),
      'theta123':0,'book':0,'diamond':0,'triangle_distinctleaves':0}
    for i,row in enumerate(G):
        for j in row:
            if i>=j:continue
            x,y=edgevalue(B,i,j,M),edgevalue(C,i,j,M)
            r['theta123']+=2*x*y
            r['book']+=2*x**3
            r['diamond']+=2*x*x
            r['triangle_distinctleaves']+=2*x*d[i]*d[j]
    return {x:y%M for x,y in r.items()}

def compute(G):
    if not G:return {name:0 for name,_,_ in ent}
    T=recover_tree(G,0,len(G));D=product_tree(T)
    P=1;Z={}
    for p in primes():
        if not D%p:continue
        A=crt_scale(T,p); r=stats(G,A,p)
        u=pow(P,-1,p)
        Z={name:Z.get(name,0)+P*((v-Z.get(name,0))*u%p) for name,v in r.items()}
        P*=p
        if P>len(G)**7:return Z

def literal(G,s,u,A):
    if len(A)==7:return int(s in G[u] and A[1]<A[-1])
    return sum(literal(G,s,v,A+(v,)) for v in G[u] if v>s and v not in A)

def direct(G,k,E):
    E=tuple(tuple(i for i,j in E if j==v) for v in range(k))
    def go(A):
        j=len(A)
        if j==k:return 1
        return sum(go(A+(v,)) for v in range(len(G)) if all(A[u] in G[v] for u in E[j]))
    return go(())

if __name__=='__main__':
    from itertools import combinations
    from random import Random
    from collections import Counter
    rng=Random(1722)
    C=coefficients()
    print('Exact C7 quotient coefficients',dict(sorted(C.items())),flush=True)
    for k in range(132):
        n=rng.randrange(2,11);p=rng.randrange(101)
        G=[set() for _ in range(n)]
        for i,j in combinations(range(n),2):
            if rng.randrange(100)<p:G[i].add(j);G[j].add(i)
        Z=compute(G)
        assert sum(C[x]*Z[x] for x in C)==14*sum(literal(G,i,i,(i,)) for i in range(n))
        if k<24:
            for name,size,E in ent:assert Z[name]==direct(G,size,E),(name,k)
    print('PASS 132 literal C7 counts and 288 direct quotient checks')
