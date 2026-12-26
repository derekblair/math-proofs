from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial,prod
from random import Random

PAIRS=((0,1),(0,2),(1,2),(3,4),(3,5),(4,5),(0,3),(1,4),(2,5))
def mat(A,B):
    if not A or not B:return []
    return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]

def evaluate(G,W,D,U,J):
    n=len(G)
    H=tuple(a for a in range(n) if len(G[a])>D)
    L=tuple(a for a in range(n) if len(G[a])<=D)
    def w(p,q,x,y):
        return W[p,q][x][y] if p<q else W[q,p][y][x]
    def ssum(data):
        return sum(data.values())
    result={}
    paths=Counter()
    for mask in product((0,1),repeat=6):
        dom=[H if t else L for t in mask]
        layout=[tuple(range(3)),tuple(range(3,6))]
        if sum(not mask[i] for i in layout[0])<sum(not mask[i] for i in layout[1]):
            layout.reverse()
        left,right=layout
        other={i:j for i,j in zip(left,right)}|{j:i for i,j in zip(left,right)}
        def triangles(A,sets):
            i,j,k=A
            for x,y,z in product(*(sets[a] for a in A)):
                v=w(i,j,x,y)*w(j,k,y,z)*w(i,k,x,z)
                if v:yield (x,y,z),v
        def tri_table(A,sets):
            return dict(triangles(A,sets))
        def replace(T,roles,i,sets):
            j=other[i];slot=roles.index(i)
            N=defaultdict(int)
            for x,val in T.items():
                for y in sets[j]:
                    z=val*w(i,j,x[slot],y)
                    if z:N[x[:slot]+(y,)+x[slot+1:]]+=z
            roles=list(roles);roles[slot]=j
            return N,roles
        def transform(sets,indices):
            T=tri_table(left,sets);roles=left
            for p in indices:T,roles=replace(T,roles,p,sets)
            return T
        def closing(T):
            i,j,k=right
            return sum(v*w(i,j,*x[:2])*w(j,k,*x[1:])*w(i,k,x[0],x[2]) for x,v in T.items())
        def side_low_factor(l,rows):
            D0={}
            for x in product(*(dom[i] for i in rows)):
                D0[x]=sum(prod(w(l,i,y,z) for i,z in zip(rows,x)) for y in dom[l])
            return D0
        llo=[i for i in left if not mask[i]]
        rlo=[i for i in right if not mask[i]]
        matched=next((i for i in llo if other[i] in rlo),None)
        if matched is not None:
            p=matched;q=other[p]
            a,b=tuple(i for i in left if i!=p);c,d=other[a],other[b]
            out=0
            for x,y in product(dom[p],dom[q]):
                scalar=w(p,q,x,y)
                if not scalar:continue
                A=tuple(u for u in dom[a] if u in G[x]);B=tuple(u for u in dom[b] if u in G[x])
                C=tuple(u for u in dom[c] if u in G[y]);E=tuple(u for u in dom[d] if u in G[y])
                if not all((A,B,C,E)):continue
                X=[[w(p,a,x,u)*w(a,b,u,v)*w(p,b,x,v) for v in B] for u in A]
                Y=[[w(b,d,v,t)*w(q,d,y,t) for t in E] for v in B]
                Z=[[w(c,d,z,t)*w(q,c,y,z) for z in C] for t in E]
                Jz=[[w(a,c,u,z) for u in A] for z in C]
                F1,F2=mat(X,Y),mat(Z,Jz)
                out+=scalar*sum(F1[i][j]*F2[j][i] for i in range(len(A)) for j in range(len(E)))
            paths["matched"]+=1
        elif len(llo)==len(rlo)==1:
            l=llo[0];z=rlo[0];a=other[z];b=other[l]
            u=next(i for i in left if i not in (l,a));v=other[u]
            S=side_low_factor(l,(a,b,u));T=side_low_factor(z,(a,b,v))
            Q=list(product(dom[a],dom[b]))
            if not all((Q,dom[u],dom[v])):
                out=0
            else:
                M=[[S[c,d,e]*w(a,u,c,e) for e in dom[u]] for c,d in Q]
                N=[[w(u,v,e,f) for f in dom[v]] for e in dom[u]]
                O=mat(M,N)
                out=sum(O[i][j]*T[c,d,f]*w(b,v,d,f)
                        for i,(c,d) in enumerate(Q) for j,f in enumerate(dom[v]))
            paths["two-cross"]+=1
        elif len(llo)<=1:
            assert not rlo
            out=closing(transform(dom,tuple(llo)+tuple(p for p in left if p not in llo)))
            paths["all-high" if not llo else "one-low"]+=1
        elif len(llo)==2:
            u,v=llo;c=next(p for p in left if p not in llo)
            A,B=other[u],other[v]
            pth=Counter()
            out=0
            for mode in product((0,1),repeat=2):
                sets=list(dom)
                for p,highish in zip((u,v),mode):
                    sets[p]=tuple(x for x in dom[p] if (len(G[x])>U)==highish)
                order=[p for j,p in enumerate((u,v)) if not mode[j]]+[p for j,p in enumerate((u,v)) if mode[j]]
                T=transform(sets,order)
                if rlo:
                    assert len(rlo)==1 and rlo[0]==other[c]
                    z=rlo[0]
                    S=side_low_factor(z,(c,A,B))
                    ic,ia,ib=(left.index(p) for p in (c,u,v))
                    out+=sum(v0*S[x[ic],x[ia],x[ib]]*w(A,B,x[ia],x[ib]) for x,v0 in T.items())
                else:
                    T,roles=replace(T,[other[p] if p in (u,v) else p for p in left],c,sets)
                    out+=closing(T)
                paths[("scattered" if rlo else "same-side")+("-mixed" if any(mode) else "-small")]+=1
        elif len(llo)==3:
            assert not rlo
            i,j,k=left; b1,b2,b3=right
            out=0
            for mode in product((0,1),repeat=3):
                sets=list(dom)
                for r,m0 in zip(left,mode):
                    sets[r]=tuple(x for x in dom[r] if (len(G[x])>J)==m0)
                if not any(mode):
                    out+=closing(transform(sets,left))
                    paths["concentrated-small"]+=1
                    continue
                p=left[mode.index(1)]; y=other[p]
                a,b=tuple(r for r in left if r!=p)
                q,s=other[a],other[b]
                for x in sets[p]:
                    Y=tuple(v for v in sets[y] if v in G[x])
                    A=tuple(v for v in sets[a] if v in G[x]);B=tuple(v for v in sets[b] if v in G[x])
                    Q,S=sets[q],sets[s]
                    if not all((Y,A,B,Q,S)):continue
                    E1=[[w(q,y,c,z)*w(p,y,x,z) for z in Y] for c in Q]
                    E2=[[w(y,s,z,d) for d in S] for z in Y]
                    T=mat(E1,E2)
                    T=[[v*w(q,s,Q[i],S[j]) for j,v in enumerate(row)] for i,row in enumerate(T)]
                    L1=[[w(a,q,u,c) for c in Q] for u in A]
                    R1=[[w(b,s,v,d) for v in B] for d in S]
                    M=mat(mat(L1,T),R1)
                    out+=sum(M[i][j]*w(a,b,u,v)*w(p,a,x,u)*w(p,b,x,v)
                             for i,u in enumerate(A) for j,v in enumerate(B))
                paths["concentrated-pivot"]+=1
        else:
            assert len(llo)==len(rlo)==1
            out=None
        result[mask]=out
    return result,paths
def direct(G,W,D):
    out=Counter()
    for x in product(range(len(G)),repeat=6):
        z=prod(W[i,j][x[i]][x[j]] for i,j in PAIRS)
        out[tuple(len(G[v])>D for v in x)]+=z
    return out

G=[set() for _ in range(18)]
for a in range(12):
    for b in range(a+1,12):G[a].add(b);G[b].add(a)
for a in range(6):G[a].add(12+a);G[12+a].add(a)
W={e:[[0 for _ in G] for _ in G] for e in PAIRS}
for (i,j),A in W.items():
    for x,y in product((i,i+6),(j,j+6)):
        A[x][y]=(-1)**(i+j+x*y)*(1+(i+j+x+y)%4)
allpaths=Counter()
for uv in (0,20):
    Z,P=evaluate(G,W,11,uv,uv)
    allpaths.update(P)
    assert len(Z)==64 and all(Z.values())
    for mask,v in Z.items():
        xs=tuple(i if t else i+6 for i,t in enumerate(mask))
        assert v==prod(W[i,j][xs[i]][xs[j]] for i,j in PAIRS)
print("all 64 signed prism role masks, both subcut extremes",dict(sorted(allpaths.items())))

rng=Random(918384)
total=0
for e in range(18):
    n=4+(e%3);G=[set() for _ in range(n)]
    for a in range(n):
        for b in range(a+1,n):
            if rng.randrange(6)>=1:G[a].add(b);G[b].add(a)
    W={o:[[rng.randint(-3,3) if y in G[x] else 0 for y in range(n)] for x in range(n)] for o in PAIRS}
    for d in (0,1,2,3,n):
        actual=direct(G,W,d)
        Z,P=evaluate(G,W,d,d//2,d//2)
        assert len(Z)==64 and all(v==actual[k] for k,v in Z.items()),(e,d,Z,actual)
        allpaths.update(P);total+=1
print("signed literal 6-role comparisons",total,"paths",dict(sorted(allpaths.items())))

def canonical_parts(k,p=()):
    if len(p)==k:
        yield p
        return
    for i in range(max(p,default=-1)+2):yield from canonical_parts(k,p+(i,))
def ordinary_test(n):
    G=[set(range(n))-{i} for i in range(n)]
    w=[[0 if x==y else -2 for y in range(n)] for x in range(n)]
    val=sum(evaluate(G,{z:w for z in PAIRS},3,1,1)[0].values())
    v=val
    for p in canonical_parts(6):
        k=max(p)+1
        if k==6 or any(p[i]==p[j] for i,j in PAIRS):continue
        C=(-1)**(6-k)*prod(factorial(p.count(a)-1) for a in range(k))
        v+=C*sum(prod(w[x[p[i]]][x[p[j]]] for i,j in PAIRS) for x in product(range(n),repeat=k))
    target=factorial(n)//factorial(n-6)//12*(-2)**9
    assert v%12==0 and v//12==target
    return target
print("complete signed ordinary checks",[ordinary_test(n) for n in (6,7)])
beta=F(52,125);h=1-beta;a=F(411,1250);dual=F(8,25);u=F(49,200)
omega=F(593,250);g=F(813,250)
exps=[1+beta*omega,h*g,1+2*beta,1+3*a,h*g+beta-a,1+4*u,1+(2-dual)*h]
assert u>=dual*h and max(exps)<F(1987,1000)
print("prism exact exponent rational budgets",*[str(v) for v in exps])
print("PRISM-INDEPENDENT-SIGNED-MASKS-PASS")
