#!/usr/bin/env python3
"""Integer replay of the finite Poisson-head guard at three rates."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

shared = run_path(str(Path(__file__).with_name("replay-finite-secant.py")))
logpair, exptable = shared["logpair"], shared["exptable"]
VAL = 2**40
CAP = 800*1024

def upper(x, table):
    return VAL if x >= 0 else table[min(32768, (-x)>>30)]

def make_modes(table):
    logs = [(0,0)] + [logpair(k,1) for k in range(1,1600)]
    total = 0
    mass = []
    for k, (lo,hi) in enumerate(logs):
        total += lo
        mass.append(upper(k*hi-total-k*VAL,table))
    return logs,mass

def thresholds():
    q1,q2=Q(39,64),Q(29,32)
    for rate,roots in [(10922,[q1]),(32768,[q1,q2]),(57344,[q2])]:
        a = Q(rate,65536)
        bound = min(Q(197,200)*(3/q-1-a/q**3) for q in roots)
        fixed = VAL**2*bound
        yield rate, fixed.numerator//fixed.denominator

def prove():
    table=exptable()
    logs,mass=make_modes(table)
    ts=list(thresholds())
    count=0
    gap=None
    j=1
    while (j-1)**2<CAP:
        l,u=(j-1)**2,min(j*j,CAP)
        vp=logpair(l,1024)[1] if l else 0
        vq=logpair(u,1024)[1]
        dl,dq=(l<<30),(u<<30)
        d=[]
        for k,(ll,_) in enumerate(logs):
            if 1024*k<l:
                d.append(max(0,k*(ll-vp-VAL)+dl))
            elif u<1024*k:
                d.append(max(0,k*(ll-vq-VAL)+dq))
            else:
                d.append(0)
        for a,limit in ts:
            hi=65536+sum(w*table[min(32768,(a*y)>>46)] for w,y in zip(mass,d))
            assert hi<limit,(j,a,hi,limit)
            gap=limit-hi if gap is None else min(gap,limit-hi)
            count+=1
        j+=1
    print(f"{count} exact Poisson-head comparisons; margin >= {gap*10**6//(VAL**2)}/1000000")

if __name__=="__main__":
    prove()
