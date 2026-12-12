from functools import lru_cache
from itertools import product
from math import factorial, prod, isqrt

def instance(n, edges, r, p, star):
    # Each petal has a lower-anchor gap and prerequisite petal mask.
    petal = {}
    gaps, req, group = [], [], []
    bands = [[p-1] for _ in range(r+2)] + [[]]
    s = n//r
    for i in range(r):
        bands[i].append(p-s)
    for _ in range(n):
        bands[r].append(p-1)
    for _ in edges:
        bands[r+1].append(p-1)
    def add(key,a,owner,*pred):
        petal[key]=len(gaps)
        gaps.append(a)
        req.append(sum(1<<petal[x] for x in pred))
        group.append(owner)
    for i in range(r):
        for v in range(n):
            add(('l',v,i), i, (i,1))
    for v in range(n):
        for i in range(r):
            add(('u',v,i),r,(r,1+v),('l',v,i))
    for e,(u,v) in enumerate(edges):
        for i,j in product(range(r), repeat=2):
            add(('e',e,i,j),r+1+(i==j),(r+1,1+e),('u',u,i),('u',v,j))
    full=(1<<len(group))-1
    @lru_cache(None)
    def visit(band, counts, mask):
        if band==r+2 and mask==full:
            return 1
        out=0
        if not any(counts) and band < r+2:
            out=visit(band+1,tuple(bands[band+1]),mask)
        for g,c in enumerate(counts):
            if c:
                # Stick is entirely independent; stalk retains a final singleton gate.
                w=c if star and g==0 else c-1 if star and c>=2 else 1
                out+=w*visit(band,counts[:g]+(c-1,)+counts[g+1:],mask)
        for j,(a,pred,(ab,ag)) in enumerate(zip(gaps,req,group)):
            bit=1<<j
            if a<=band and (not mask&bit) and (mask&pred)==pred and (ab<band or counts[ag]==0):
                out+=visit(band,counts,mask|bit)
        return out
    ans=visit(0,tuple(bands[0]),0)
    info=visit.cache_info()
    visit.cache_clear()
    return ans, info.currsize

def trash(n, edges, r):
    # Remove petals selected for the constant choice 'shape'; for this
    # purpose selected color 0 at each vertex is allowed even if not proper.
    petal={}
    masklist=[]
    def add(key, *pred):
        petal[key]=len(masklist)
        masklist.append(sum(1<<petal[k] for k in pred if k in petal))
    for v in range(n):
        for i in range(1,r):
            add(('l',v,i))
            add(('u',v,i),('l',v,i))
    for e,(u,v) in enumerate(edges):
        for i,j in product(range(r), repeat=2):
            if i or j:
                add(('e',e,i,j),('u',u,i),('u',v,j))
    full=(1<<len(masklist))-1
    @lru_cache(None)
    def f(mask):
        if mask==full:
            return 1
        return sum(f(mask|(1<<j)) for j,b in enumerate(masklist) if not mask&(1<<j) and mask&b==b)
    return f(0)

def verify(n,es,r,p):
    a,asz=instance(n,es,r,p,False)
    b,bsz=instance(n,es,r,p,True)
    s=n//r
    fact=factorial(p-1)**(r+2)*factorial(p-s-1)**r*factorial(p-2)**(n+len(es))
    colors=sum(all(c.count(i)==s for i in range(r)) and all(c[u]!=c[v] for u,v in es)
               for c in product(range(r),repeat=n))
    aux=trash(n,es,r)
    crt=factorial(s)**r*factorial(n)*factorial(len(es))*aux*colors
    assert b==a*fact
    assert a%p==crt%p, (a%p,crt%p)
    assert b%p==(crt*fact)%p
    print(n,es,r,p,'states',asz,bsz,'A',a,'B',b,'aux',aux,'colors',colors,'residues',a%p,b%p,flush=True)

if __name__=='__main__':
    verify(2,[],2,11)
    verify(2,[(0,1)],2,13)
    verify(2,[(0,1)],2,17)
    verify(2,[(0,1)],1,7)
