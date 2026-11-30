from cmath import exp
from fractions import Fraction
from itertools import product
from math import sqrt,log2,comb
from random import Random
rng=Random(0)

def norm(v):
    return sqrt(sum(abs(x)**2 for x in v))
def apply_phase(v,t,phases,perm,signs):
    new=[0j]*len(v)
    for i,z in enumerate(v):
        new[perm[i]]=z*phases[i]*signs[i]
    return new

# Independent finite pure-state unitary controls. Select differing
# query coordinates by masked phase-flips and replay common random
# between-query unitaries. Include coherent interference by a DFT.
def dft(v):
    n=len(v)
    return [sum(z*exp(2j*3.141592653589793*j*k/n) for k,z in enumerate(v))/sqrt(n) for j in range(n)]
for _ in range(600):
    n=8
    real=ideal=[complex(rng.uniform(-1,1),rng.uniform(-1,1)) for _ in range(n)]
    vnorm=norm(real)
    real=ideal=[x/vnorm for x in real]
    remaining=set(rng.sample(range(n),rng.randrange(n+1)))
    bd=0.
    for t in range(8):
        if remaining and rng.randrange(2): remaining.pop()
        signs_i=[rng.choice((1,-1)) for _ in range(n)]
        signs_r=[-a if j in remaining else a for j,a in enumerate(signs_i)]
        bd+=2*sqrt(sum(abs(ideal[j])**2 for j in remaining))
        phases=[exp(2j*rng.random()) for _ in range(n)]
        perm=rng.sample(range(n),n)
        ideal=dft(apply_phase(ideal,t,phases,perm,signs_i))
        real=dft(apply_phase(real,t,phases,perm,signs_r))
    assert norm([a-b for a,b in zip(real,ideal)])<=bd+1e-10

# Explicitly distinguish every feasible outcome set for a small channel,
# not just calculate the total-variation expression.
for _ in range(200):
    counts=[[rng.randrange(1,5) for _ in range(3)] for _ in range(3)]
    W=[[Fraction(x,sum(row)) for x in row] for row in counts]
    P=[sum(W[k][y] for k in range(3))/3 for y in range(3)]
    delta=[(W[k][y]-P[y])/3 for k,y in product(range(3),repeat=2)]
    width=max(abs(sum(z for z,b in zip(delta,bits) if b)) for bits in product((0,1),repeat=9))
    assert width==sum(abs(z) for z in delta)/2
for g in product(range(3),repeat=4):
    n=4
    py=[Fraction(g.count(y),n) for y in range(3)]
    width=Fraction(sum(abs(Fraction(int(g[k]==y))-py[y]) for k,y in product(range(n),range(3))),2*n)
    assert width==1-sum(p*p for p in py)

# Small adaptive opening sequence, with next color selected from candidate
# and previously opened share, compared via the exact full transcript law.
from collections import Counter
for b,prime in [(1,5),(2,5)]:
    surv=[Counter(),Counter()]
    for world in range(2):
        for k,v in product(range(prime),repeat=2):
            candidate=k if world==0 else v
            for coef in product(range(prime),repeat=b):
                order=list(range(1,prime))
                history=[]
                for r in range(b):
                    idx=(candidate+sum(history))%len(order)
                    x=order.pop(idx)
                    share=sum(c*x**j for j,c in enumerate((k,*coef)))%prime
                    history +=[x,share]
                surv[world][candidate,*history]+=1
    assert surv[0]==surv[1]

assert abs(log2(2*comb(128,64)*258)-192+58.81733854440296)<1e-10
assert abs(18+.5*(log2(258)-192+log2(1+2**-64))+73.99438637228837)<1e-10
print("600 coherent hybrid tests; 200 exhaustive channel decisions;",
      "81 deterministic channels; 2 complete adaptive opening games; crossover checked")
