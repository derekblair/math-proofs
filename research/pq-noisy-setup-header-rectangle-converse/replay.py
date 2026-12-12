from fractions import Fraction as F
from collections import Counter
from itertools import product
from random import Random

def counts(d,r,latent):
    u=1<<d;V=range(u);tab={}
    for xs in product(V,repeat=r):
        if latent:
            w=sum(prod(3**(d-(x^c).bit_count()) for x in xs) for c in V)
        else:
            w=3**(d-(xs[0]^xs[1]).bit_count())
        tab[xs]=w
    return tab
def prod(xs):
    out=1
    for x in xs:out*=x
    return out

def rectangles(d,r,latent):
    T=counts(d,r,latent);D=sum(T.values());u=1<<d
    subs=[(mask,mask.bit_count()) for mask in range(1<<u)]
    for boxes in product(subs,repeat=r):
        masks=[m for m,k in boxes];total=prod(k for m,k in boxes)
        val=sum(w for xs,w in T.items() if all(m>>x&1 for m,x in zip(masks,xs)))
        # Each marginal uniform; eta=2/3 here (both distinct source tests).
        assert val**3*u**(2*r)<=D**3*total**2
    return len(subs)**r

def converse(rows,dec,chi):
    D=len(rows);r=len(dec);M=len({w for _,_,w in rows});L=2
    A=Counter((s,w) for K,s,w in rows);W=Counter(w for K,s,w in rows)
    Q=Counter((s,w) for K,s,w in rows if all(dec[i][w][k]==s for i,k in enumerate(K)))
    eps=sum(abs(F(A[s,w],D)-F(W[w],L*D)) for w in W for s in range(L))/2
    delta=1-F(sum(Q.values()),D)
    overlap=sum(min(F(Q[s,w],D),F(W[w],L*D)) for w in W for s in range(L))
    assert overlap>=1-eps-delta
    # tau=4/3; power-four certificate of the strong converse.
    assert overlap**4<=F(M**3,L**(1+3*chi))

def random_wrappers():
    rng=Random(192284)
    raw=[K for K,c in counts(1,2,False).items() for _ in range(c)]
    for z in range(200):
        M=rng.randrange(1,5)
        dec=[[[rng.randrange(2) for _ in range(2)] for _ in range(M)] for _ in range(2)]
        for chi in (0,1):
            ans=[]
            for K in raw:
                for s in range(2):
                    if chi==0:s=rng.randrange(2)
                    # omniscient randomized header conditional on input and target
                    options=[w for w in range(M) if all(dec[i][w][k]==s for i,k in enumerate(K))]
                    w=rng.choice(options) if options else rng.randrange(M)
                    ans.append((K,s,w))
            converse(ans,dec,chi)

if __name__=='__main__':
    a=rectangles(3,2,False);b=rectangles(2,3,True)
    random_wrappers()
    print('PASS',a+b,'exact noisy-source rectangles and 400 exact synthetic wrapper converses')
