from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial
from itertools import product, permutations
def paths(G,v,k,seen=None):
    if seen is None:seen=(v,)
    if not k:yield seen;return
    for w in G[v]:
        if w not in seen:yield from paths(G,w,k-1,seen+(w,))
def cycles(G,v,k):
    A=defaultdict(list);B=defaultdict(list)
    for p in paths(G,v,k//2):A[p[-1]].append(p)
    for p in paths(G,v,k-k//2):B[p[-1]].append(p)
    for w in A.keys()&B.keys():
        for p in A[w]:
            for q in B[w]:
                if set(p[1:-1]).isdisjoint(q[1:-1]):
                    yield p+q[-2:0:-1]
def variants(G,v,k,g):
    for s in range((k-g)//2+1):
        for stem in paths(G,v,s):
            for c in cycles(G,stem[-1],k-2*s):
                if set(stem[:-1]).isdisjoint(c):
                    r=(c[1],c[-1]) if s==0 else (stem[1],stem[1])
                    yield (s,r,c)
def features(c):
    d=tuple(c)*2
    return {min(p,p[::-1]):k for k in range(1,len(c)+1) for i in range(len(c))
        for p in [d[i:i+k]]}
def word_class(c):
    cc=list(c)*2
    a=[tuple(cc[i:i+len(c)]) for i in range(len(c))]
    return min(a+[z[::-1] for z in a])
def compositions_by_perm(R):
    res=Counter({():1})
    for j in range(1,R+1):
        for p in permutations(range(j)):
            seen=set();l=[]
            for i in range(j):
                if i in seen:continue
                s=0
                while i not in seen:
                    seen.add(i);s+=1;i=p[i]
                l.append(s)
            res[tuple(sorted(l))]+=Fraction((-1)**(j-len(l)),factorial(j))
    return dict(res)
def eval_hist(A,B,z,R):
    fcache={}
    for s in range(1,R+1):
        F=lambda k: (z**k-1)**s
        fcache[s]=[0]+[F(k)-2*F(k-1)+(F(k-2) if k>=2 else 0)
            for k in range(1,max([len(c) for c in A+B])+1)]
    total=0
    for ids,w in compositions_by_perm(R).items():
        da=Counter(); db=Counter(); deta=Counter();detb=Counter()
        for C,d,dt in [(A,da,deta),(B,db,detb)]:
            for c in C:
                F=features(c); can=word_class(c)
                for keys in product(F,repeat=len(ids)):
                    # First side owns fixed length coefficient; second side is plain.
                    coeff=1
                    if d is da:
                        for t,p in zip(ids,keys):coeff*=fcache[t][F[p]]
                    d[keys]+=coeff
                    dt[(can,keys)]+=coeff
        total+=w*(sum(v*db[k] for k,v in da.items())-sum(v*detb[k] for k,v in deta.items()))
    ass=Counter(map(word_class,A));bss=Counter(map(word_class,B))
    return total+sum(v*bss[c]*z**len(c) for c,v in ass.items())
def interpolate(samples):
    # Plain Newton forward interpolation with exact rationals.
    row=list(samples);co=[Fraction(0)]*len(row);basis=[Fraction(1)]
    for i in range(len(samples)):
        for j,b in enumerate(basis):co[j]+=row[0]*b
        row=[b-a for a,b in zip(row,row[1:])]
        nb=[Fraction(0)]*(len(basis)+1)
        for j,b in enumerate(basis):nb[j]-=b*i/(i+1);nb[j+1]+=b/(i+1)
        basis=nb
    return co
def nb_trace(G,v,h):
    ans=0
    for a in G[v]:
        d=Counter({(v,a):1})
        for _ in range(1,h):
            q=Counter()
            for (x,y),t in d.items():
                for z in G[y]-{x}:q[y,z]+=t
            d=q
        ans+=sum(t for (x,y),t in d.items() if y==v and x!=a)
    return ans
def count_by_root(G,h,g):
    tt=0;mm=0;comp2=0;stempos=0;pairs=0
    for root in G:
        tt+=nb_trace(G,root,h)
        for a in range(g,h-g+1):
            A=defaultdict(list); B=defaultdict(list)
            for s,key,c in variants(G,root,a,g):A[s,key].append(c)
            for s,key,c in variants(G,root,h-a,g):B[s,key].append(c)
            for (s,(i,j)),X in A.items():
                for (t,(k,l)),Y in B.items():
                    if j==k or l==i:continue
                    # Independent small-control audit of overlap component cap
                    # and spectrum. Production uses the uniform rank cap.
                    H=Counter(); R=0
                    for x,y in product(X,Y):
                        I=set(x)&set(y); H[len(I)]+=1; pairs+=1
                        stempos+=int(s+t>0)
                        if word_class(x)!=word_class(y):
                            def ee(c):return {frozenset(p) for p in zip(c,c[1:]+c[:1])}
                            rr=len(I)-len(ee(x)&ee(y))
                            R=max(R,rr);comp2+=int(rr>=2)
                    assert R<=2
                    samples=[eval_hist(X,Y,z,R) for z in range(min(map(len,X+Y))+1)]
                    zz=interpolate(samples)
                    assert all(zz[i]==H[i] for i in range(len(zz)))
                    mm+=sum(Fraction(k,v+s+t+int(s+t>0)) for v,k in enumerate(zz) if k)
    return (tt-Fraction(h,2)*mm)/(2*h),pairs,comp2,stempos
def graph(n,edges):
    a={i:set() for i in range(n)}
    for x,y in edges:a[x].add(y);a[y].add(x)
    return a
def ring(n,offset=0):
    return [(i+offset,(i+1)%n+offset) for i in range(n)]
fixtures=[
 ("triangle",graph(3,ring(3)),3,6),
 ("cube", graph(8,[(i,i^b) for i in range(8) for b in (1,2,4) if i<(i^b)]),4,8),
 ("theta g6",graph(8,[(0,2+2*i) for i in range(3)]+[(2+2*i,3+2*i) for i in range(3)]+[(3+2*i,1) for i in range(3)]),6,12),
 ("quad g6",graph(10,[(0,2+2*i) for i in range(4)]+[(2+2*i,3+2*i) for i in range(4)]+[(3+2*i,1) for i in range(4)]),6,12),
 ("barbell g5",graph(10,ring(5)+ring(5,5)+[(0,5)]),5,12),
 ("long barbell g7",graph(15,ring(7)+ring(7,7)+[(0,14),(14,7)]),7,18),
 ("Heawood",graph(14,[(i,7+(i+s)%7) for i in range(7) for s in (0,1,3)]),6,12)]
for z,G,g,h in fixtures:
    brute=sum(1 for r in G for p in paths(G,r,h-1) if r in G[p[-1]])//(2*h)
    h1,p,c,s=count_by_root(G,h,g)
    assert h1==brute, (z,h1,brute)
    print(z,h1,p,c,s,flush=True)
