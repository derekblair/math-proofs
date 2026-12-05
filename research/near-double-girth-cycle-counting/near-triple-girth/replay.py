from collections import Counter, defaultdict
from itertools import combinations, product
from fractions import Fraction
from math import comb, factorial
from functools import lru_cache
from double_control import paths, variants, nb_trace, interpolate, graph, ring

def long_halves(G,o,b,g,stemlen,side,port):
    k=b-2*stemlen
    half=[k//2,k-k//2][side]
    for stem in paths(G,o,stemlen):
        if stemlen and stem[1]!=port:continue
        for p in paths(G,stem[-1],half):
            if (stemlen or p[1]==port) and not set(stem[:-1])&set(p):
                yield p,(stem,p[-1])

@lru_cache(None)
def subpaths(p,iscycle):
    px=p*2 if iscycle else p
    return {min(t,t[::-1]):i for i in range(1,len(p)+1)
          for j in range(len(p) if iscycle else len(p)-i+1)
          for t in [px[j:j+i]]}

@lru_cache(None)
def perms(R):
    from double_control import compositions_by_perm
    return compositions_by_perm(R)

@lru_cache(None)
def moments(p,iscycle,R,z,weighted):
    F=subpaths(p,iscycle)
    def c(s,i):
        f=lambda k:(z**k-1)**s if k>=0 else 0
        return f(i)-2*f(i-1)+f(i-2)
    entries=[]
    co={(j,i):c(j,i) for j in range(1,R+1) for i in set(F.values())}
    for ids,w in perms(R).items():
        for x in product(F,repeat=len(ids)):
            y=int(w*factorial(R)) if weighted else 1
            if weighted:
                for s,k in zip(ids,x):y*=co[s,F[k]]
            if y:entries.append(((ids,x),y))
    return entries

def excluded(p):
    return tuple(sorted([(0,u) for u in p[1:-1]]+
        [(1,min(u,v),max(u,v)) for u,v in zip(p[1:-1],p[2:-1])]))
@lru_cache(None)
def poly(R,u,w):
    def f(x):
        y=1
        for j in range(1,R+1):y*=j-x
        return y
    return sum((-1)**(u+w-i-j)*comb(u,i)*comb(w,j)*f(i-j)
               for i in range(u+1) for j in range(w+1))
def distinct_terms(p,R,w):
    F=excluded(p)
    for i in range(R+1):
        for s in combinations(F,i):
            num=sum(v[0] for v in s)
            b=poly(R,i-num,num) if w else 1
            if b:yield s,b

def compose(A,B,C):
    D=defaultdict(list)
    for (ab,bc),a in B.items():
        if a:D[ab].append((bc,a))
    return sum(w*x*C.get((ac,bc),0) for (ab,ac),w in A.items() if w
               for bc,x in D[ab])


def cap_counts(A,L):
    r=0
    for a in A:
        for p,_ in L:
            F=set(subpaths(a,True)) & set(subpaths(p,False))
            r=max(r,sum(len(w)==1 for w in F)-sum(len(w)==2 for w in F))
    return r

def exact_for_cells(A,B,C,z,ra,rc,rb):
    U,V,W=(Counter() for _ in range(3))
    for p,stem_anchor in B:
        X=list(moments(p,False,ra,z,False));Y=list(distinct_terms(p,rb,True))
        for i in range(3):
            w=(1-z)**i*z**(2-i)
            if not w:continue
            for s in combinations(sorted((p[0],p[-1])),i):
                for ((k,_),(l,v)) in product(X,Y):V[(k,s),(stem_anchor,l)]+=w*v
    for p,stem_anchor in C:
        X=list(moments(p,False,rc,z,False));Y=list(distinct_terms(p,rb,False))
        for ((k,_),(l,_)) in product(X,Y):W[k,(stem_anchor,l)]+=1
    ab={k for k,l in V};ac={k for k,l in W}
    for a in A:
        X=moments(a,True,ra,z,True)
        Y=[(k,w) for k,w in moments(a,True,rc,z,True) if k in ac]
        for i in range(3):
            for s in combinations(sorted(a),i):
                for k,w in X:
                    if (k,s) not in ab:continue
                    for l,v in Y:U[(k,s),l]+=w*v
    ztot=compose(U,V,W)
    den=factorial(ra)*factorial(rb)*factorial(rc)*z*z
    assert ztot%den==0
    return ztot//den

def literal(A,B,C):
    out=Counter(); both=0
    for p,key in B:
        for q,key2 in C:
            if key!=key2 or set(p[1:-1])&set(q[1:-1]):continue
            # Literal reconstructed simple long core.
            for a in A:
                z=len(set(a)&(set(p)|set(q)))
                out[z]+=1
                both+=int(p[0] in a and p[-1] in a)
    return out,both

def marked(G,o,h,g,stats,limit_groups=None):
    ans=0; checked=0
    for a in range(g,h//2+1):
        b=h-a
        for s in range((a-g)//2+1):
            tags=defaultdict(list)
            for s1,key,c in variants(G,o,a,g):
                if s1==s:tags[key].append(c)
            for (af,al),A in tags.items():
              for t in range((b-g)//2+1):
                for bf,bl in product(G[o],repeat=2):
                    if al==bf or af==bl:continue
                    B=list(long_halves(G,o,b,g,t,0,bf))
                    C=list(long_halves(G,o,b,g,t,1,bl))
                    if not B or not C:continue
                    H,both=literal(A,B,C)
                    ra,rc=cap_counts(A,B),cap_counts(A,C)
                    # Use actual connected component count for smaller semantic replay.
                    rb=max((sum(1 if w[0]==0 else -1 for w in (set(excluded(p))&set(excluded(q)))) 
                              for p,k in B for q,l in C if k==l),default=0)
                    if max(ra,rb,rc)>1 and len(A)>3:
                        # Full exact checking on these larger groups is expensive;
                        # only use selected small hosts in this replay.
                        assert max(ra,rb,rc)<=2
                    degree=min(a-2*s,b-2*t)
                    values=[exact_for_cells(A,B,C,z,ra,rc,rb) for z in range(1,degree+2)]
                    assert values==[sum(w*z**q for q,w in H.items()) for z in range(1,degree+2)], (o,a,s,t,af,al,bf,bl)
                    # Interpolate at 1..degree+1 by first recovering coefficients in z-1.
                    coeff=interpolate(values);recovered=Counter()
                    for j,v in enumerate(coeff):
                        for q in range(j+1):recovered[q]+=v*comb(j,q)*(-1)**(j-q)
                    assert all(recovered[i]==H[i] for i in range(degree+1))
                    for q,w in recovered.items():
                        if w:ans+=Fraction(w*(1 if a==b else 2),q+s+t+int(s+t>0))
                    stats.update({'groups':1,'nonempty':int(bool(H)),
                      'positive-stem':int(bool(H) and s+t>0),
                      'both shared endpoint example': both,
                      'multicomponent cap':int(max(ra,rb,rc)>1),
                      'positive exact query':sum(H.values())})
                    checked+=1
                    if limit_groups and checked>=limit_groups:return ans
    return ans

def check_overall(name,G,g,h):
    stats=Counter();T=0;Z=0
    for o in G:
        T+=nb_trace(G,o,h)
        Z+=marked(G,o,h,g,stats)
    count=(T-Fraction(h,2)*Z)/(2*h)
    direct=sum(1 for o in G for p in paths(G,o,h-1) if o in G[p[-1]])//(2*h)
    assert count==direct,(count,direct)
    print(name,'h',h,'total',direct,dict(stats),flush=True)
    return stats

test=[
 ('square',graph(4,ring(4)),4,8),
 ('theta',graph(5,[(0,u) for u in (2,3,4)]+[(1,u) for u in (2,3,4)]),4,8),
 ('square-pentagon barbell',graph(9,ring(4)+ring(5,4)+[(0,4)]),4,11),
 ('triangle-square figure-eight',graph(6,ring(3)+[(0,3),(3,4),(4,5),(5,0)]),3,7),
 ('eleven with square chord',graph(11,ring(11)+[(0,3)]),4,11),
 ('mixed connected',graph(20,ring(4)+ring(5,4)+[(0,4),(2,9)]+ring(11,9)+[(9,12)]),4,11),
 ('octagon + linked squares',graph(8,ring(8)+[(0,3),(4,7)]),4,10)]
aggregate=Counter()
for args in test:aggregate.update(check_overall(*args))
assert all(aggregate[x]>0 for x in ('positive-stem','both shared endpoint example','multicomponent cap'))
print('all controls',dict(aggregate),flush=True)
