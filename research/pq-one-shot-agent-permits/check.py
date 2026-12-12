from itertools import combinations, permutations
from random import Random

def subsets(xs,k):
    return combinations(xs,k)

# Compute touched tree nodes and actual complement frontier by traversal,
# independently of the closed forms.
def literal(h,S):
    frontier=[]
    nodes=0
    def rec(lo,hi):
        nonlocal nodes
        if not any(x in S for x in range(lo,hi)):
            frontier.append((lo,hi))
        elif lo+1<hi:
            nodes+=1
            mid=(lo+hi)//2
            rec(lo,mid)
            rec(mid,hi)
    rec(0,1<<h)
    return nodes,len(frontier)
allsets=0
for h in range(1,5):
    N=1<<h
    max_all=0
    for k in range(N+1):
        max_p=max_f=0
        for S in subsets(range(N),k):
            p,f=literal(h,set(S))
            assert f==1+p-k
            max_p=max(p,max_p)
            max_f=max(f,max_f)
            allsets+=1
        bound=sum(min(1<<d,k) for d in range(h))
        assert max_p==bound and max_f==1+bound-k
        max_all=max(max_all,max_f)
    assert max_all==N//2

# Literal one-at-a-time frontier transition for every complete n=8 order.
traces=0
for seq in permutations(range(8)):
    F={(0,8)}
    running=0
    seen=set()
    for i in seq:
        cont=[(a,b) for a,b in F if a<=i<b]
        assert len(cont)==1
        a,b=cont[0]
        F.remove((a,b))
        while b-a>1:
            m=(a+b)//2
            running+=1
            if i<m:
                F.add((m,b))
                b=m
            else:
                F.add((a,m))
                a=m
        seen.add(i)
        assert set().union(*(set(range(a,b)) for a,b in F))==set(range(8))-seen
        assert (running,len(F))==literal(3,seen)
    assert F==set() and running==7
    traces+=1

# Verify a rooted spent-bitmap transaction using collision-free nested
# commitments as a reference combinatorial model (not a real hash).
def build(bits):
    if len(bits)==1:return ("leaf",bits[0])
    m=len(bits)//2
    return ("node",build(bits[:m]),build(bits[m:]))
def proof(i,T,h):
    if h==0:return []
    if i<1<<(h-1):return [*proof(i,T[1],h-1),T[2]]
    return [*proof(i-(1<<(h-1)),T[2],h-1),T[1]]
def root(i,flag,P):
    T=("leaf",flag)
    for S in P:
        T=("node",S,T) if i%2 else ("node",T,S)
        i//=2
    return T
rng=Random(0)
trans=0
for _ in range(500):
    h=5
    bits=[False]*(1<<h)
    expected=build(bits)
    for action in range(80):
        i=rng.randrange(1<<h)
        P=proof(i,expected,h)
        good=root(i,False,P)==expected
        assert good==(not bits[i])
        if good:
            before=expected
            expected=root(i,True,P)
            bits[i]=True
            assert expected==build(bits) and before!=expected
        trans+=1

# Independently validate the asymmetric binary decoder degradation
# using exact rational channel multiplication over a finite rate grid.
from fractions import Fraction
from math import log2
from itertools import product
rates=[Fraction(j,12) for j in range(12)]
degrades=0
for a,b,A,B in product(rates,repeat=4):
    if a>A or b>B or A+B>=1:continue
    den=1-a-b
    u=((1-b)*(A-a)+a*(B-b))/den
    v=(b*(A-a)+(1-a)*(B-b))/den
    assert 0<=u<=1 and 0<=v<=1 and u+v<1
    matrix=((1-b,b),(a,1-a))
    post=((1-v,v),(u,1-u))
    actual=tuple(tuple(sum(matrix[i][l]*post[l][j] for l in range(2))
                       for j in range(2)) for i in range(2))
    assert actual==((1-B,B),(A,1-A))
    degrades+=1

def ent(p):
    return 0 if p in (0,1) else -p*log2(p)-(1-p)*log2(1-p)
for beta in [.01,.125,.4,.6,.9]:
    c=log2(1+(1-beta)*beta**(beta/(1-beta)))
    grid=max(ent((1-beta)*j/10000)-j*ent(beta)/10000 for j in range(10001))
    assert abs(grid-c)<1e-7

assert 1024*3309==3388416
assert 3309+64+1024*640==658733
assert 3309+64+1023*64==68845
assert 3309+32*64+1024*320==333037
print(allsets,"complete subset states;",traces,"complete action orders;",trans,"unique-commit decisions;",degrades,"exact channel degradations")
