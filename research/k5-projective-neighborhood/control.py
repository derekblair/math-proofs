from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

ROLES = range(5)
PAIRS = tuple(combinations(ROLES, 2))
A, B, C, D, E = ROLES

def edge(adj, i, j, a, b):
    return adj.get((i,j,a,b) if i < j else (j,i,b,a), 0)

def setedge(adj, i, j, a, b, v):
    adj[(i,j,a,b) if i < j else (j,i,b,a)] = v

def brute(dom, adj, un):
    ans = 0
    for r in product(*dom):
        ans += prod(un[i,r[i]] for i in ROLES)*prod(edge(adj,i,j,r[i],r[j]) for i,j in PAIRS)
    return ans

def quotient(dom, adj, un, e, d):
    other = [i for i in ROLES if i not in (e,d)]
    res = {k:v for k,v in adj.items() if e not in k[:2] and v}
    ud = {k:v for k,v in un.items() if k[0] != e}
    groups = {}
    agg = defaultdict(F)
    nongroup = 0
    for t in dom[e]:
        sig = []
        lam = un[e,t]
        for i in other:
            row = [(x,edge(adj,e,i,t,x)) for x in dom[i] if edge(adj,e,i,t,x)]
            if not row:
                nongroup += 1
                break
            scale = row[0][1]
            lam *= scale
            sig.append(tuple((x,F(v)/scale) for x,v in row))
        else:
            sig = tuple(sig)
            if sig not in groups:
                j = groups[sig] = len(groups)
                ud[e,j] = 1
                for i,row in zip(other,sig):
                    for x,v in row:
                        setedge(res,e,i,j,x,v)
            j = groups[sig]
            for x in dom[d]:
                v = edge(adj,e,d,t,x)
                if v:
                    agg[j,x] += lam*v
    for (j,x),v in agg.items():
        if v:
            setedge(res,e,d,j,x,v)
    nd = list(dom)
    nd[e] = tuple(range(len(groups)))
    return nd,res,ud,len(agg),sum(v == 0 for v in agg.values()),nongroup

def staged(groups, adj, un):
    def internal(x):
        return prod(un[i,v] for i,v in x)*prod(edge(adj,i,j,u,v) for (i,u),(j,v) in combinations(x,2))
    def cross(x,y):
        return prod(edge(adj,i,j,u,v) for i,u in x for j,v in y)
    X,Y,Z = groups
    xw,yw,zw = tuple([internal(x) for x in axis] for axis in groups)
    left = [[cross(x,y)*w for y in Y] for x,w in zip(X,xw)]
    right = [[cross(y,z)*w for z in Z] for y,w in zip(Y,yw)]
    target = [[cross(x,z)*w for z,w in zip(Z,zw)] for x in X]
    return sum(t*sum(l*r[j] for l,r in zip(row,right))
               for row,h in zip(left,target) for j,t in enumerate(h))

def axes(dom, indices, adj, sparse=False):
    out = []
    for idx in indices:
        out.append([tuple(zip(idx,x)) for x in product(*(dom[i] for i in idx))
                    if not sparse or len(idx)!=2 or edge(adj,*idx,*x)])
    return out

def contract(dom, adj, un, e, d, cutoff, stats, sparse_pins=False):
    a,b,c = [i for i in ROLES if i not in (e,d)]
    high=[]
    ans=0
    for t in dom[c]:
        nbr = list(dom)
        for i in (a,b,d,e):
            nbr[i] = [x for x in dom[i] if edge(adj,c,i,t,x)]
        degree = sum(len(nbr[i]) for i in (a,b,d,e))
        if degree > cutoff:
            high.append(t)
            stats['high'] += 1
            continue
        stats['low'] += 1
        nu = dict(un)
        for i in (a,b,d,e):
            for x in nbr[i]:
                nu[i,x] *= edge(adj,c,i,t,x)
        if sparse_pins:
            pin_axes=axes(nbr,[(e,d),(a,),(b,)],adj,True)
            stats['pin_ED_triangles'] += len(pin_axes[0])
        else:
            pin_axes=axes(nbr,[(a,b),(d,),(e,)],adj)
        ans += un[c,t]*staged(pin_axes,adj,nu)
    nd = list(dom)
    nd[c] = high
    return ans+staged(axes(nd,[(a,b),(e,d),(c,)],adj,True),adj,un)

def draw(rng):
    return rng.choice((0,0,0,1,-1,2,-3,F(1,2),F(-2,3)))

def fixture(seed):
    rng=Random(seed)
    e,d=rng.sample(list(ROLES),2)
    dom=[tuple(range(rng.randrange(1,5))) for i in ROLES]
    dom[e]=tuple(range(5))
    un={(i,x):draw(rng) for i in ROLES for x in dom[i]}
    adj={}
    for i,j in PAIRS:
        for a,b in product(dom[i],dom[j]):
            setedge(adj,i,j,a,b,draw(rng))
    for i in ROLES:
        if i in (e,d):
            continue
        # Proportional rows 0/1/2; other e rows independently generated.
        profile=[rng.choice((0,1,-2,F(2,5))) for _ in dom[i]]
        profile[0]=1
        for t in (0,1,2):
            scale=rng.choice((-2,-1,1,3,F(-2,3)))
            for x,v in zip(dom[i],profile):
                setedge(adj,e,i,t,x,v*scale)
    return dom,adj,un,e,d

def main():
    stats=Counter()
    for seed in range(450):
        dom,adj,un,e,d=fixture(seed)
        nd,na,nu,q,zeros,dropped=quotient(dom,adj,un,e,d)
        ref=brute(dom,adj,un)
        assert ref==brute(nd,na,nu)
        assert len(nd[e]) <= 3
        assert sum(bool(v) for v in na.values()) <= sum(bool(v) for v in adj.values())
        assert q>=sum(e in k[:2] and d in k[:2] and bool(v) for k,v in na.items())
        stats['checks']+=1
        stats['zero_groups']+=zeros
        stats['empty_rows']+=dropped
        stats['nonzero_results']+=bool(ref)
        stats['negative_results']+=ref<0
        for cutoff in (0,4,8,16):
            assert ref==contract(nd,na,nu,e,d,cutoff,stats), (seed,cutoff)
            stats['checks']+=1
            assert ref==contract(nd,na,nu,e,d,cutoff,stats,True), (seed,cutoff)
            stats['checks']+=1
        c=[r for r in ROLES if r not in (e,d)][-1]
        def size(i,j):
            return sum(bool(edge(na,i,j,a,b)) for a,b in product(nd[i],nd[j]))
        t=sum(bool(edge(na,c,d,u,v) and edge(na,c,e,u,w) and edge(na,d,e,v,w))
              for u,v,w in product(nd[c],nd[d],nd[e]))
        assert t*t <= size(c,d)*size(c,e)*size(d,e)
        stats['triangle_budget_checks']+=1
    # Isolate both exact arithmetic cancellation and a true reject against m**.7.
    dom=[(0,),(0,),(0,),(0,), (0,1)]
    adj={(a,b,x,y):1 for a,b in PAIRS for x,y in product(dom[a],dom[b])}
    un={(i,x):1 for i in ROLES for x in dom[i]}
    un[E,1]=-1
    nd,na,nu,q,zeros,dropped=quotient(dom,adj,un,E,D)
    assert len(nd[E])==q==zeros==1 and brute(dom,adj,un)==contract(nd,na,nu,E,D,0,stats)==0
    assert (10**10 > 20**7) and 8**10 <= 20**7
    d=F(367,1000)
    g=F(7,10)
    c=1-d
    P=1+(F(17,8)*d)
    W=(g+c+g*c)**2/(4*g*c)
    assert c*(1+g)>g
    assert P==F(14239,8000)<F(17799,10000)
    assert W==F(315453121,177240000)<F(1779808,1000000)
    assert W<F(17799,10000)
    delta=F(3759,10000)
    P2=F(27,20)+delta+delta**2/(4*(delta+F(7,20)))
    c2=1-delta
    W2=(g+c2+g*c2)**2/(4*g*c2)
    assert c2*(1+g)>g
    assert P2==F(14721783,8296000)<F(1774565,1000000)
    assert W2==F(31010153409,17474800000)<F(1774565,1000000)
    for k in sorted(stats):
        print(k, stats[k])
    print('exact pin/core exponents',P,W)
    print('refined pin/core exponents',P2,W2)
    print('explicit cancellation/reject/threshold controls passed')

if __name__=='__main__':
    main()
