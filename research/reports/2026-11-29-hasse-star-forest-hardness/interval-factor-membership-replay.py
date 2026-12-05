#!/usr/bin/env python3
"""Promised interval-star membership: weighted compatibility multipartite count."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import importlib.util
from math import factorial,prod
from pathlib import Path
from random import Random

pfile=Path(__file__).with_name("interval-star-filter-replay.py")
spec=importlib.util.spec_from_file_location("star_oracle",pfile)
oracle=importlib.util.module_from_spec(spec)
spec.loader.exec_module(oracle)


def multiply_binomial(poly,d,p):
    out=poly+[0]*d
    for i,c in enumerate(poly):
        out[i+d]=(out[i+d]-c)%p
    return out


def factor_colors(k, arcs, pads, p):
    n=k+sum(pads)+sum(x[2] for x in arcs)
    poly=defaultdict(lambda:[1])
    for i,j,d in arcs:
        poly[i,j]=multiply_binomial(poly[i,j],d,p)
    # Each factor color is a distinct variable tuple plus its copy count.
    factors=[]
    def unary(x, options):
        factors.append(((x,),[( (i,), w) for i,w in options if w]))
    for ij,a in sorted(poly.items()):
        unary(("weight",ij), [(i,w) for i,w in enumerate(a)])
    unary(("prefix",0),[(0,1)])
    for t in range(1,k+1):
        prev=("exp",t,0)
        unary(prev,[(pads[t-1],1)])
        crossing=[ij for ij in sorted(poly) if t in ij]
        for l,ij in enumerate(crossing,1):
            nxt=("exp",t,l)
            d=len(poly[ij])-1
            opts=[]
            for h in range(d+1):
                add=h if ij[0]==t else d-h
                for z in range(n+1-add):
                    opts.append(((z,h,z+add),1))
            factors.append(((prev,("weight",ij),nxt),opts))
            prev=nxt
        pp,pn=("prefix",t-1),("prefix",t)
        opts=[((u,e,u+1+e),1) for u in range(n) for e in range(n-u)]
        factors.append(((pp,prev,pn),opts))
        unary(pn,[(v,pow(v,-1,p)) for v in range(1,n+1)])
    return factors


def compatible_count(factors):
    """Exact colored clique count with parallel weight copies compressed."""
    tables=[(keys,rows) for keys,rows in factors]
    def walk(i,known):
        if i==len(tables):
            return 1
        keys,options=tables[i]
        result=0
        for row,mult in options:
            if any(v in known and known[v]!=a for v,a in zip(keys,row)):
                continue
            add = {v:a for v,a in zip(keys,row) if v not in known}
            known.update(add)
            result+=mult*walk(i+1,known)
            for v in add:
                del known[v]
        return result
    return walk(0,{})


def run():
    r=Random(36625)
    modular=0
    for k in range(1,5):
        for z in range(12):
            arcs=[]
            for _ in range(z%5):
                i=r.randint(1,k)
                arcs.append((i,r.randint(i+1,k+1),r.randint(1,3)))
            pads=tuple(r.randrange(3) for _ in range(k))
            n=k+sum(pads)+sum(d for _,_,d in arcs)
            count=oracle.grouped_count(k,arcs,pads)
            p=oracle.prime_above(n)
            for _ in range(2):
                factors=factor_colors(k,arcs,pads,p)
                c=compatible_count(factors)
                res=c * factorial(n) * pow(prod(d for _,_,d in arcs),-1,p)
                assert res%p==count%p
                modular+=1
                p=oracle.prime_above(p)
    print(f"{modular} labelled ideal-to-factor graph modular comparisons")


if __name__=="__main__":
    run()
