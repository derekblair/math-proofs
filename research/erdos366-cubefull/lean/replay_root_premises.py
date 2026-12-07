#!/usr/bin/env python3
"""Independently check named rational premises against IntCover root rows."""
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
from random import Random
import re
import sys

R=F(247,1000)

def evaluator(kind,x,i,j):
    a,b,c=(x[k]+x[3+k] for k in range(3))
    m0,m1=sum(x[:3]),sum(x[3:])
    w0,w1=(sum((3+k)*x[k+e] for k in range(3)) for e in (0,3))
    m=m0+m1
    u,v=x[i],x[3+j]
    return [w0-1,w1-1,R-m0,R-m1,R-b-c,R-(m+2*b)/3,R-(m+2*c)/3,
            *(x[k]-u for k in range(3) if k!=i),
            *(x[3+k]-v for k in range(3) if k!=j),
            *([R-(m-u-v)] if kind==0 else [R-(m-w0+(i+2)*u),R-(m-w1+(j+2)*v)]),
            -a,a-F(2,3),-b,b-F(1,2),-c,c-F(2,5)]

def coefficients(mode,i,j):
    z=(F(0),)*6
    base=evaluator(mode,z,i,j)
    em=[evaluator(mode,(F(0),)*k+(F(1),)+(F(0),)*(5-k),i,j)
        for k in range(6)]
    return [tuple(v-u for v in row)+(u,) for row,u in zip(zip(*em),base)]

def put_integer(row):
    d=lcm(*(r.denominator for r in row))
    return tuple(int(d*r) for r in row)

def exact_rows(path):
    s=next(x for x in path.read_text().splitlines() if x.startswith('def rootRows'))
    return [tuple(map(int,m.split(','))) for m in re.findall('⟨([^⟩]+)⟩',s)]

def replay(folder):
    k=total=0
    for i,j in product(range(3),repeat=2):
        if i>j:continue
        for mode in (0,1):
            f=folder / f'IntCover{k:02d}.lean'
            rows=exact_rows(f)
            expected=list(map(put_integer,coefficients(mode,i,j)))
            assert rows==expected, (k,i,j,mode)
            total+=len(rows)
            k+=1
    print('Exact named premise coefficient checks:',total,'across',k,'roots')
    rng=Random(4247)
    for i,j in product(range(3),repeat=2):
        for mode in (0,1):
            for _ in range(400):
                x=tuple(F(rng.randrange(100),rng.randrange(1,100)) for _ in range(6))
                aa=evaluator(mode,x,i,j)
                bb=evaluator(mode,x[3:]+x[:3],j,i)
                # Shared sums/budgets/failures are invariant up to
                # exchanging the endpoints; this includes the two
                # largest-coordinate inequalities within each endpoint.
                order=[1,0,3,2,4,5,6,9,10,7,8]
                order+=([11] if mode==0 else [12,11])
                order+=list(range(12+mode,len(aa)))
                assert [aa[t] for t in order]==bb
    print('Exact endpoint swap controls: 7200; both modular arms')

if __name__=='__main__':
    replay(Path(sys.argv[1]))
