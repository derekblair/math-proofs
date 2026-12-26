from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

def dot(x,y): return sum((a*b for a,b in zip(x,y)),F())
def spdot(x,y): return sum((v*y.get(j,0) for j,v in x.items()),F())
def entry(factors,t): return prod(f.get(j,0) for f,j in zip(factors,t))

def independent_rank(xs,dims):
    tuples=list(product(*(range(n) for n in dims)))
    a=[[F(entry(x,t)) for t in tuples] for x in xs]
    r=0
    for j in range(len(tuples)):
        p=next((p for p in range(r,len(a)) if a[p][j]),None)
        if p is None: continue
        a[p],a[r]=a[r],a[p]
        for p in range(r+1,len(a)):
            h=a[p][j]/a[r][j]
            if h:
                for k in range(j,len(tuples)): a[p][k]-=h*a[r][k]
        r+=1
    return r

class Axis:
    def __init__(self,n):
        self.m=1<<(n-1).bit_length()
        bins={i:[i-self.m] if i-self.m<n else [] for i in range(self.m,self.m*2)}
        for i in range(self.m-1,0,-1): bins[i]=bins[2*i]+bins[2*i+1]
        self.bins=bins
    def interval_dot(self,x,y):
        acc=defaultdict(F)
        for j,v in x.items():
            if not y.get(j,0): continue
            jn=self.m+j
            p=v*y[j]
            while jn:
                acc[jn]+=p
                jn//=2
        return acc

def fit(xs,dims,cap,st):
    axes=[Axis(n) for n in dims]
    B=[];P=[];I=[];G=[];maps={};H=[]
    for x in xs:
        r=len(B)
        h=[dot([entry(x,p) for p in P],col) for col in zip(*I)]
        full=lambda a,b:prod(spdot(q,s) for q,s in zip(a,b))
        g=[full(x,b) for b in B]; gx=full(x,x)
        sq=gx-2*dot(h,g)+dot(h,(dot(h,row) for row in G))
        w=[-v for v in h]+[F(1)]
        allrows=B+[x]
        def residual(t): return dot(w,(entry(row,t) for row in allrows))
        assert sq>=0 and (sq==0)==all(not residual(t) for t in product(*(range(n) for n in dims))
                                    )
        if not sq:
            H.append(h); st['dependent']+=1
            continue
        if r==cap:
            st['cap_rejections']+=1
            return
        for i,y in enumerate(allrows):
            maps[i,r]=[ax.interval_dot(a,b) for ax,a,b in zip(axes,x,y)]
        box=[1]*len(dims)
        def norm():
            s=sum(w[i]*w[j]*prod(m.get(node,0) for m,node in zip(maps[i,j],box))*(1 if i==j else 2)
                  for i in range(r+1) for j in range(i,r+1))
            assert s==sum(residual(t)**2 for t in product(*(ax.bins[node] for ax,node in zip(axes,box))))
            st['exact_box_comparisons']+=1
            return s
        assert norm()==sq
        skip=0
        for k,ax in enumerate(axes):
            while box[k]<ax.m:
                box[k]*=2
                if norm()==0:
                    skip+=1
                    box[k]+=1
                    assert norm()>0
                st['pivot_descents']+=1
        p=tuple(x-ax.m for x,ax in zip(box,axes))
        assert p not in P and residual(p)
        st['zero_child_skips']+=skip
        q=[entry(b,p) for b in B];u=[dot(row,q) for row in I];vv=residual(p)
        I=[[I[i][j]+u[i]*h[j]/vv for j in range(r)]+[-u[i]/vv]
           for i in range(r)]+[[-h[j]/vv for j in range(r)]+[1/vv]]
        G=[row+[v] for row,v in zip(G,g)]+[g+[gx]]
        B.append(x);P.append(p);H.append([F(0)]*r+[F(1)])
        for i,j in product(range(r+1),repeat=2):
            assert dot(I[i],(entry(row,P[j]) for row in B))==(i==j)
        st['borders']+=1
    for x,h in zip(xs,H):
        for t in product(*(range(n) for n in dims)):
            assert entry(x,t)==dot(h,(entry(b,t) for b in B))
    return B,H

def draw(rng):
    return rng.choice([0,0,0,F(-1),F(1),F(3),F(-2,3)])

def tensors(seed):
    rng=Random(seed)
    k=seed%3+1
    dims=[rng.randrange(1,5) for _ in range(k)]
    ps=[[(draw(rng),draw(rng)) for i in range(n)] for n in dims]
    xs=[tuple({i:a+t*b for i,(a,b) in enumerate(p) if a+t*b} for p in ps) for t in range(5)]
    xs.append(xs[1])
    xs.append(tuple({i:v for i in range(n) if (v:=draw(rng))} for n in dims))
    xs.append(tuple({} for n in dims))
    return xs,dims

R=tuple(range(5)); PAIRS=tuple(combinations(R,2))
def get(adj,i,j,s,t): return adj.get((i,j,s,t) if i<j else (j,i,t,s),0)
def put(adj,i,j,s,t,v): adj[(i,j,s,t) if i<j else (j,i,t,s)]=v
def row(dom,adj,i,j,x): return {y:v for y in dom[j] if (v:=get(adj,i,j,x,y))}
def norm(row):
    k=row[min(row)]
    return tuple((i,v/F(k)) for i,v in sorted(row.items())),k
def exact(dom,adj,un):
    return sum(prod(un[i,x[i]] for i in R)*prod(get(adj,i,j,x[i],x[j]) for i,j in PAIRS)
               for x in product(*dom))

def compressed(dom,adj,un,e,a,b,c,d,st):
    gs=defaultdict(list)
    for x in dom[e]:
        aa,bb,cc,dd=(row(dom,adj,e,i,x) for i in (a,b,c,d))
        if aa and bb and cc and dd and un[e,x]:
            tag,l=norm(aa)
            gs[tag].append((un[e,x]*l,(bb,cc),dd))
    out={k:v for k,v in adj.items() if e not in k[:2]}
    oun={k:v for k,v in un.items() if k[0]!=e}
    qq=0;w=0
    for tag,vs in gs.items():
        xx=[x for _,x,_ in vs]
        bas,hs=fit(xx,[len(dom[b]),len(dom[c])],len(xx),st)
        qq+=len(bas)*len(set().union(*(set(y) for _,_,y in vs)))
        for j,(rr,ss) in enumerate(bas):
            oun[e,w]=1
            for i,pr in [(a,tag),(b,rr.items()),(c,ss.items())]:
                for y,v in pr: put(out,e,i,w,y,v)
            agg=defaultdict(F)
            for (l,_,ds),h in zip(vs,hs):
                if len(h)>j:
                    for y,v in ds.items(): agg[y]+=l*h[j]*v
            for y,v in agg.items(): put(out,e,d,w,y,v)
            st['aggregate_zeros']+=sum(v==0 for v in agg.values())
            w+=1
    nd=list(dom);nd[e]=range(w)
    return nd,out,oun,qq

def signed(seed,st):
    rng=Random(seed)
    e,a,b,c,d=rng.sample(R,5)
    dom=[range(rng.randrange(1,4)) for _ in R]
    dom[e]=range(5)
    un={(i,x):draw(rng) for i in R for x in dom[i]}
    adj={}
    for i,j in PAIRS:
        for x,y in product(dom[i],dom[j]): put(adj,i,j,x,y,draw(rng))
    anchor=[1]+[draw(rng) for _ in list(dom[a])[1:]]
    for x in dom[e]:
        scale=rng.choice([F(1),F(-2),F(1,2)])
        for y,v in zip(dom[a],anchor): put(adj,e,a,x,y,v*scale)
    for i in (b,c):
        pts=[(F(1),F(0))]+[(draw(rng),draw(rng)) for _ in list(dom[i])[1:]]
        for x in dom[e]:
            for y,(f,g) in enumerate(pts): put(adj,e,i,x,y,f+x*g)
    nd,na,nu,q=compressed(dom,adj,un,e,a,b,c,d,st)
    ref=exact(dom,adj,un)
    assert ref==exact(nd,na,nu)
    assert q>=sum(bool(v) for k,v in na.items() if e in k[:2] and d in k[:2])
    st['signed_K5_checks']+=1
    st['nonzero_K5_results']+=bool(ref)

def family(st):
    a,b,c,d,e=R
    dom=[range(n) for n in [6,6,6,4,15]]
    adj={}
    for i,j in PAIRS:
        for x,y in product(dom[i],dom[j]): put(adj,i,j,x,y,(x+1)**y)
    for x in dom[e]:
        g=x//5;t=x%5+1
        for y in dom[a]: put(adj,e,a,x,y,(g+1)**y)
        for i in (b,c):
            offset=0 if i==b else 10
            for y in dom[i]: put(adj,e,i,x,y,(offset+2*g+1)**y+t*(offset+2*g+2)**y)
    un={(i,x):1 for i in R for x in dom[i]}
    for qr in R:
        for aa in combinations([i for i in R if i!=qr],2):
            profiles={tuple(norm(row(dom,adj,qr,i,x))[0] for i in aa) for x in dom[qr]}
            assert len(profiles)==len(dom[qr])
            st['singleton_two_anchor_tests']+=1
    nd,na,nu,q=compressed(dom,adj,un,e,a,b,c,d,st)
    assert len(nd[e])==9 and q==36 and exact(nd,na,nu)==exact(dom,adj,un)
    rs=[tuple(row(dom,adj,e,i,x) for i in (a,b,c)) for x in dom[e]]
    assert independent_rank(rs,[len(dom[i]) for i in (a,b,c)])==9
    st['explicit_global_rank_checks']+=1

def main():
    st=Counter()
    for seed in range(240):
        xs,dims=tensors(seed)
        r=independent_rank(xs,dims)
        cap=seed%7
        f=fit(xs,dims,cap,st)
        assert (f is None)==(r>cap)
        f=fit(xs,dims,8,st)
        assert len(f[0])==r
        st['independent_rank_tests']+=2
        st[f'tensor_order_{len(dims)}']+=1
    for seed in range(250): signed(seed,st)
    family(st)
    for g,d,u,v,bound in [
        (F(7,10),F(3759,10000),F(14721783,8296000),F(31010153409,17474800000),F(1774565,1000000)),
        (F(9,10),F(431,1000),F(15327,8000),F(392475721,204840000),F(1916012,1000000))]:
        ap=1+F(17,8)*d if d<=g/2 else 1+g/2+d+d*d/(4*(d+g/2))
        c=1-d
        wp=(g+c+g*c)**2/(4*g*c)
        assert c*(g+1)>g and (ap,wp)==(u,v) and max(ap,wp)<bound
        print('gamma,pin,core,threshold',g,ap,wp,bound)
    for k in sorted(st): print(k,st[k])
    print('passed')

if __name__=='__main__':main()
