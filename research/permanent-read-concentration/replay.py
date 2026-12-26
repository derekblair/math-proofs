from itertools import product,permutations
from math import prod,factorial
from random import Random
from permanent import count,choose,split,signs,constants

def literal(A):
    return sum(prod(A[i][j] for i,j in enumerate(P)) for P in permutations(range(len(A))))

def ryser(A):
    n=len(A)
    return sum((-1)**(n-sum(X))*prod(sum(v*z for v,z in zip(X,r)) for r in A)
               for X in product((0,1),repeat=n))

rng=Random(771093)
n=3;hits=0
for X in product((0,1),repeat=n*n):
    A=[X[n*i:n*(i+1)] for i in range(n)]
    wanted=literal(A);assert wanted==ryser(A)
    for b in range(n+1):
        M=b%3
        S=[rng.randint(-M,M) for _ in range(n)]
        assert count(A,b,M,S,audit=True)[0]==wanted
        if sum(v<<j for j,v in enumerate(X))%17==0:
            assert count(A,b,M,audit=True)[0]==wanted
        hits+=1
print('all 3x3 matrices and all splits',hits)

q=0
for n in range(1,9):
    for d in range(1,n+1):
        S=set(rng.sample(range(n),d))
        for A in ([[int((j-i)%n in S) for j in range(n)] for i in range(n)],
                  [[rng.randrange(2) for _ in range(n)] for __ in range(n)]):
            wanted=literal(A);assert wanted==ryser(A)
            assert count(A,n//2,1,audit=True)[0]==wanted
            q+=1
print('regular and arbitrary larger matrices',q)
A=[[1]*6 for _ in range(6)]
assert count(A,2,1,audit=True)[0]==factorial(6)

n=6;b=2;M=1;H,_=split(A,b)
Z=[constants(H,x) for x,_ in signs(n-b)]
assert any(any(abs(c)>M for c in C) for C in Z)
s,T,initial,trace=choose(H,b,M)
def live(v):
    return sum(sum(c==a for c,a in zip(C,v))<=b for C in Z)
for i,(num,den) in enumerate(trace):
    suffix=list(product(range(-M,M+1),repeat=n-i-1))
    opts=[sum(live(s[:i]+[a]+list(p)) for p in suffix) for a in range(-M,M+1)]
    assert num==min(opts)==opts[s[i]+M] and den==len(suffix)
assert T==live(s) and initial[1]*T<=initial[0]
print('all completions of conditional scores with ineligible points')
