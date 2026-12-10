from itertools import combinations, product
from math import comb
from fractions import Fraction
p=7
def lin(A,b,d):
    W=[[v%p for v in (*a,z)] for a,z in zip(A,b)]
    pivot=[]
    for j in range(d):
        k=len(pivot)
        for s in range(k,len(W)):
            if W[s][j]: break
        else: continue
        W[k],W[s]=W[s],W[k]
        a=pow(W[k][j],-1,p)
        W[k]=[x*a%p for x in W[k]]
        for s in range(len(W)):
            if s==k: continue
            f=W[s][j]
            W[s]=[(x-f*y)%p for x,y in zip(W[s],W[k])]
        pivot.append(j)
    if any(row[-1] and not any(row[:-1]) for row in W):return None
    sol=[0]*d
    for i,j in enumerate(pivot):sol[j]=W[i][-1]
    return tuple(sol)
def ev(c,x):return sum(a*x**k for k,a in enumerate(c))%p
def pmul(A,B):
    Z=[0]*(len(A)+len(B)-1)
    for a,x in enumerate(A):
        for b,y in enumerate(B):Z[a+b]=(Z[a+b]+x*y)%p
    return Z
def moments(xs,vec,r):
    return tuple(sum(v*pow(x,j,p) for x,v in zip(xs,vec))%p for j in range(r))
def projection(xs,S,A):
    g=[1]
    for i in A:g=pmul(g,[-xs[i],1])
    return tuple(sum(S[j+k]*c for k,c in enumerate(g))%p for j in range(len(S)-len(A))),g

def finder(xs,z,e):
    # polynomial-time method: increasing-order exact key-equation solves.
    for k in range(e+1):
        a=lin([z[i:i+k] for i in range(len(z)-k)],[-z[i+k] for i in range(len(z)-k)],k)
        if a is None:continue
        roots=tuple(i for i,x in enumerate(xs) if ev((*a,1),x)==0)
        if len(roots)!=k: return None
        mag=lin([[pow(xs[i],j,p) for i in roots] for j in range(len(z))],z,k)
        if mag is None or any(not v for v in mag):return None
        return roots

def shortfinder(xs,z,e):
    # pair of feasible supports must not simply differ by added zero amplitudes.
    found=[]
    for k in range(e+1):
        for S in combinations(range(len(xs)),k):
            q=lin([[pow(xs[i],j,p) for i in S] for j in range(len(z))],z,k)
            if q is not None and all(q):found.append(S)
    return found
checks=0
for n,a,e in ((4,1,1),(5,1,2),(6,1,2),(7,2,2)):
    x=tuple(range(n)); r=a+2*e
    for A in combinations(range(n),a):
        I=tuple(i for i in range(n) if i not in A)
        xI=tuple(x[i] for i in I)
        u=[(3*i+1)%p for i in range(n)]
        z,g=projection(x,moments(x,u,r),A)
        assert z==moments(xI,[ev(g,x[i])*u[i] %p for i in I],2*e)
        zero=list([0]*len(I))
        for k in range(e+1):
            for E in combinations(range(len(I)),k):
                for values in product(range(1,p),repeat=k):
                    obs=[u[i] for i in I]
                    w=zero[:]
                    for i,h in zip(E,values):
                        obs[i]=(obs[i]+h)%p
                        w[i]=(-h*ev(g,xI[i]))%p
                    zobs=moments(xI,[v*ev(g,y)%p for v,y in zip(obs,xI)],2*e)
                    d=tuple((u-v)%p for u,v in zip(z,zobs))
                    assert d==moments(xI,w,2*e)
                    assert finder(xI,d,e)==E
                    checks+=1
print('PASS',checks,'error/erasure projections and polynomial-time locator checks')

# Small exact short-sketch controls and list frequencies. Fp outputs, not an RO claim.
shortchecks=0
for m,e,d in ((5,2,1),(6,2,1),(7,3,1),(7,3,2)):
    xs=tuple(range(m))
    fibers={}
    for k in range(e+1):
        for A in combinations(range(m),k):
            for h in product(range(1,p),repeat=k):
                Z=moments(tuple(xs[i] for i in A),h,e+d)
                fibers.setdefault(Z,[]).append(A)
    good=total=0
    for Z,As in fibers.items():
        assert sorted(shortfinder(xs,Z,e))==sorted(As)
        assert len(set(As))==len(As)
        for A in As:
            if len(A)==e:total+=1;good+=len(As)==1
        shortchecks+=1
    assert total==comb(m,e)*(p-1)**e
    assert good<=p**(e+d)
    print(f'PASS short m={m} e={e} d={d}: exact {good}/{total} unique at weight=e; syndrome fibers={len(fibers)}')
print('PASS',shortchecks,'short-syndrome fibers cross-checked against exact enumeration')

# Abstract final consistency and rank safety, with every collision mask (some
# changed field-word returns stay unmarked). Nontrivial t and all polynomials.
checks2=0
n,a,e,t=6,1,2,3
x=tuple(range(n))
for A in combinations(range(n),a):
    I=tuple(i for i in range(n) if i not in A)
    for coeff in product(range(p),repeat=t):
        honest=[ev(coeff,z) for z in x]
        for k in range(e+1):
            for E in combinations(I,k):
                returned=honest[:]
                for u in E: returned[u]=(returned[u]+1)%p
                for d in range(k+1):
                    for detected in combinations(E,d):
                        J=tuple(i for i in I if i not in detected)
                        candidate=lin([[pow(x[j],l,p) for l in range(t)] for j in J],
                            [returned[j] for j in J],t)
                        assert candidate is None or candidate==coeff
                        assert (candidate is not None)==(d==k)
                        checks2+=1
print('PASS',checks2,'honest words/fault subsets/all collision-mask safety controls')

n,a,e,b=64,8,12,133
m=n-a;t=m-e;N=comb(m,e);V=sum(comb(m,j) for j in range(e+1))
base=n*1088+(n-t)*32
assert (N,V,base)==(558383307300,752157638794,70272)
assert ((b*(a+2*e)+7)//8,(b*(a+e+2)+7)//8)==(532,366)
assert 2**129*V<(2**b-1)**2 and 2**129*e<2**b
assert (128+(N-1).bit_length()+7)//8==21
# Exact 167-bit failure obstruction via first pairwise Bonferroni terms.
c=Fraction(1-Fraction(1,2**256),2**167)
assert (N-1)*c-comb(N-1,2)*c*c>Fraction(1,2**128)
print('PASS exact n64/a8/e12 bit/byte/quanta counts and fixed-fault error bounds')
