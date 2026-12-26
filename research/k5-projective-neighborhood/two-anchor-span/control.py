from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

R=tuple(range(5))
PAIRS=tuple(combinations(R,2))

def gaussian_rank(rows, columns):
    a=[[F(row.get(j,0)) for j in columns] for row in rows]
    r=0
    for j in range(len(columns)):
        p=next((p for p in range(r,len(a)) if a[p][j]),None)
        if p is None: continue
        a[p],a[r]=a[r],a[p]
        for p in range(r+1,len(a)):
            h=a[p][j]/a[r][j]
            if h:
                for k in range(j,len(columns)):
                    a[p][k]-=h*a[r][k]
        r+=1
    return r

def dot(x,y): return sum((a*b for a,b in zip(x,y)),F())

def spdot(x,y): return sum((v*y.get(j,0) for j,v in x.items()),F())

def fit(rows, columns, cap, stats):
    G=[]; P=[]; I=[]; gram=[]; H=[]
    for x in rows:
        r=len(G)
        xp=[x.get(j,0) for j in P]
        h=[dot(xp,col) for col in zip(*I)]
        prodcol=lambda j:dot(h,(row.get(j,0) for row in G))
        v=spdot(x,x)-2*sum((a*prodcol(j) for j,a in x.items()),F())
        v+=dot(h,(dot(h,row) for row in gram))
        assert v>=0 and (v==0)==all(x.get(j,0)==prodcol(j) for j in columns)
        if v==0:
            stats['dependent']+=1
            H.append(h)
            continue
        if r==cap:
            stats['rejections']+=1
            return
        j=next(j for j in columns if x.get(j,0)!=prodcol(j))
        assert j not in P
        p=[row.get(j,0) for row in G]
        t=x[j] if j in x else F()
        schur=t-dot(h,p)
        u=[dot(row,p) for row in I]
        I=[[I[i][j]+u[i]*h[j]/schur for j in range(r)]+[-u[i]/schur]
           for i in range(r)]+[[-h[j]/schur for j in range(r)]+[1/schur]]
        gx=[spdot(x,row) for row in G]
        gram=[row+[v] for row,v in zip(gram,gx)]+[gx+[spdot(x,x)]]
        G.append(x); P.append(j); H.append([F(0)]*r+[F(1)])
        stats['borders']+=1
        for i,k in product(range(r+1),repeat=2):
            assert dot([row[P[k]] if P[k] in row else 0 for row in G],I[i])==(i==k)
    return G,H

def get(ed,i,j,a,b): return ed.get((i,j,a,b) if i<j else (j,i,b,a),0)
def put(ed,i,j,a,b,v): ed[(i,j,a,b) if i<j else (j,i,b,a)]=v

def rows(ed,i,j,x,dom):
    return {v:get(ed,i,j,x,v) for v in dom[j] if get(ed,i,j,x,v)}

def norm(row):
    t=row[min(row)]
    return tuple((j,v/F(t)) for j,v in sorted(row.items())),t

def exact(dom,un,ed):
    return sum(prod(un[i,p[i]] for i in R)*prod(get(ed,i,j,p[i],p[j]) for i,j in PAIRS)
               for p in product(*dom))

def compress(dom,un,ed,e,a,b,c,d,cap,stats):
    group=defaultdict(list)
    for x in dom[e]:
        ra,rb,rd=(rows(ed,e,j,x,dom) for j in (a,b,d))
        if not ra or not rb or not rd or not un[e,x]: continue
        na,sa=norm(ra); nb,sb=norm(rb)
        group[na,nb].append((un[e,x]*sa*sb,rows(ed,e,c,x,dom),rd))
    ox={k:v for k,v in ed.items() if e not in k[:2]}
    ou={k:v for k,v in un.items() if k[0]!=e}
    od=list(dom); js=0; q=0
    for (na,nb),entries in group.items():
        x=[v[1] for v in entries]
        columns=list(sorted(set().union(*(set(row) for row in x))))
        y=[v[2] for v in entries]
        r=gaussian_rank(x,columns)
        check=fit(x,columns,cap,stats)
        assert (check is None)==(r>cap)
        if check is None: return
        base,H=check
        assert len(base)==r
        for row,h in zip(x,H):
            assert all(dot(h,(b.get(j,0) for b in base))==row.get(j,0) for j in columns)
        q+=r*len(set().union(*(set(row) for row in y)))
        for k,br in enumerate(base):
            w=js; js+=1
            ou[e,w]=1
            for role,row in [(a,na),(b,nb),(c,br.items())]:
                for j,v in row:
                    put(ox,e,role,w,j,v)
            zz=defaultdict(F)
            for (ell,_,yr),h in zip(entries,H):
                if k<len(h):
                    for j,v in yr.items():
                        zz[j]+=ell*h[k]*v
            for j,v in zz.items():
                put(ox,e,d,w,j,v)
            stats['aggregate_zeros']+=sum(v==0 for v in zz.values())
    od[e]=list(range(js))
    return od,ou,ox,q

def gen(seed):
    rng=Random(seed)
    e,a,b,c,d=rng.sample(R,5)
    dom=[list(range(rng.randint(1,4))) for _ in R]
    dom[e]=list(range(5))
    val=lambda: rng.choice([0,0,1,-2,F(2,3),F(-3,2),3])
    ed={}; un={(i,x):val() for i in R for x in dom[i]}
    for i,j in PAIRS:
        for x,y in product(dom[i],dom[j]):
            put(ed,i,j,x,y,val())
    for j in (a,b):
        r=[1]+[val() for y in dom[j][1:]]
        for t in dom[e][:4]:
            scale=rng.choice([-2,3,F(1,2)])
            for y,v in zip(dom[j],r):
                put(ed,e,j,t,y,v*scale)
    p=[1]+[val() for y in dom[c][1:]]
    q=[-2]+[val() for y in dom[c][1:]]
    for t in dom[e][:4]:
        for y in dom[c]:
            put(ed,e,c,t,y,p[y]+t*q[y])
    return dom,un,ed,e,a,b,c,d

def family(stats):
    a,b,c,d,e=R
    dom=[list(range(n)) for n in (8,8,8,3,9)]
    ed={}
    for i,j in PAIRS:
        for x,y in product(dom[i],dom[j]):
            put(ed,i,j,x,y,(x+1)**y)
    for t in dom[e]:
        g=t//3
        for i in (a,b):
            for y in dom[i]:
                put(ed,e,i,t,y,(g+1)**y)
        for y in dom[c]:
            put(ed,e,c,t,y,(2*g+1)**y+(1+t%3)*(2*g+2)**y)
    un={(i,x):1 for i in R for x in dom[i]}
    for i,j in product(R,repeat=2):
        if i==j: continue
        keys={tuple(norm(rows(ed,i,jj,x,dom))[0] for jj in R if jj not in (i,j)) for x in dom[i]}
        assert len(keys)==len(dom[i])
        stats['singleton_three_profile_tests']+=1
    for i,j in PAIRS:
        assert gaussian_rank([rows(ed,i,j,x,dom) for x in dom[i]],dom[j])>=3
    nd,nu,ne,q=compress(dom,un,ed,e,a,b,c,d,2,stats)
    assert len(nd[e])==6 and len(dom[e])==9 and q==18
    assert exact(dom,un,ed)==exact(nd,nu,ne)
    assert compress(dom,un,ed,e,a,b,c,d,1,stats) is None
    v=[[F((i+1)**j) for j in range(4)] for i in range(4)]
    gram=[{j:sum(row[i]*row[j] for row in v) for j in range(4)} for i in range(4)]
    assert gaussian_rank(gram,list(range(4)))==4
    stats['barrier_full_rank']+=1

def main():
    st=Counter()
    for seed in range(350):
        dom,un,ed,*o=gen(seed)
        nd,nu,ne,q=compress(dom,un,ed,*o,6,st)
        ref=exact(dom,un,ed)
        assert ref==exact(nd,nu,ne)
        assert len(nd[o[0]])<=len(dom[o[0]])
        assert sum(bool(v) for k,v in ne.items() if o[0] in k[:2] and o[-1] in k[:2])<=q
        compress(dom,un,ed,*o,seed%3,st)
        st['weighted_contractions']+=1
        st['nonzero_contractions']+=bool(ref)
    family(st)
    for g,d,bound,etag,ctag in [
        (F(7,10),F(3759,10000),F(1774565,1000000),F(14721783,8296000),F(31010153409,17474800000)),
        (F(997,1000),F(47,100),F(1998785,1000000),F(1599,800),F(42247102681,21136400000))]:
        c=1-d
        p=1+F(17,8)*d if d<=g/2 else 1+g/2+d+d*d/(4*(d+g/2))
        assert c*(1+g)>g
        w=(g+c+g*c)**2/(4*g*c)
        assert p==etag and w==ctag and max(p,w)<bound
        print('gamma,pin,core,threshold',g,p,w,bound)
    for k in sorted(st):
        print(k,st[k])
    print('passed')

if __name__=='__main__':main()
