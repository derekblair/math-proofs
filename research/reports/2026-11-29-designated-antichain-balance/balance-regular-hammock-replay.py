"""Exact color-shuffle + central neutral counts; direct labelled ideal cross-check."""
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial, comb
from random import Random
R=Random(310027)
def side(T):
    sets=[]
    for _ in range(R.randrange(1,3)):
        a=list(T);R.shuffle(a)
        k=R.randrange(len(T)//2+1)
        sets += [frozenset(a[2*j:2*j+2]) for j in range(k)]
        sets += [frozenset([v]) for v in a[2*k:]]
    sets += [frozenset()]*R.randrange(2)
    return sets
def factors(S,x,y):
    M=len(S); a=sum(x in s for s in S);b=sum(x in s and y in s for s in S)
    one=Fraction(a,M-a+1)
    total=Fraction((M+1)*(M+2),(M+1-a)*(M+2-b))
    return [Fraction(1),one,total-1-one]
def cf(sides,g,t,left,right):
    return sum(comb(g+t-x-y,t-x-y)*a*b
               for x,a in enumerate(factors(sides[0],*left))
               for y,b in enumerate(factors(sides[1],*right)))
def make(T,D,U,g,word):
    t=len(T);nd=len(D);nu=len(U); n=t+nd+nu+g
    p=[0]*n
    def ad(a,b):p[b]|=1<<a
    for a,b in zip(word,word[1:]):ad(a,b)
    for i,s in enumerate(D,t):
        for v in T:
            if v not in s:ad(i,v)
        for x in range(t+nd,n):ad(i,x)
    for j,s in enumerate(U,t+nd+g):
        for v in T:
            if v not in s:ad(v,j)
        for x in range(t+nd,t+nd+g):ad(x,j)
    return p
def lc(p):
    full=(1<<len(p))-1
    @lru_cache(None)
    def f(m):
        if m==full:return 1
        return sum(f(m|1<<i) for i,q in enumerate(p)if not(m>>i&1) and not(q&~m))
    return f(0)
def run(t,g):
    T=list(range(t));D,U=side(T),side(T);pairs=list(combinations(T,2))
    assert all(len(set(sum(i in s for s in S) for i in T))==1 for S in [D,U])
    heavy=None
    for S in [D,U]:
        for i,j in pairs:
            if 4*sum(i in s and j in s for s in S)>len(S) and heavy is None:heavy=(i,j)
    x,y=heavy or (0,1)
    tab={(i,j,k,l):cf((D,U),g,t,(i,j),(k,l)) for i,j in pairs for k,l in pairs if len({i,j,k,l})==4}
    def act(a):return tuple(sorted(y if i==x else x if i==y else i for i in a))
    for (i,j,k,l),a in tab.items():
        b=tab[act((i,j))+act((k,l))]
        assert Fraction(51,100)<=a/b<=Fraction(100,51)
    for q in range(4):
        w=R.sample(T,t)
        a=tab[tuple(sorted(w[:2]))+tuple(sorted(w[-2:]))]
        assert lc(make(T,D,U,g,w))==factorial(len(D))*factorial(len(U))*factorial(g)*a
    return len(tab),heavy is not None
if __name__=="__main__":
    z=v=0
    for i in range(72):
        m,h=run(5+i%2,i%3);z+=m;v+=h
    print("regular fixtures, exact labelled-template checks, swaps, heavy-pair fixtures:",72,288,z,v)
