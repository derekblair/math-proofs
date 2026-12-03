#!/usr/bin/env python3
"""Independent bounded catalogue via solving the five circuit equations."""
from itertools import combinations,product
from math import lcm
from pathlib import Path
from sys import argv
import sympy as s
from verify_five_seven import W,Z,dot,dy
from smallest_seven import compact_types

def build(top):
    P=set()
    powers=[1<<i for i in range(2,top.bit_length())]
    for ids in combinations(range(7),5):
        A=s.Matrix([W[j]for j in ids])
        u=next(u for u in range(6) if A.col_join(s.Matrix([[int(i==u)for i in range(6)]])).det())
        F=A.col_join(s.Matrix([[int(i==u)for i in range(6)]])).inv()
        den=lcm(*(int(q.q)for q in F))
        Q=[[int(den*q)for q in r]for r in F.tolist()]
        alpha=[r[-1]for r in Q]
        for b in product(powers,repeat=5):
            beta=[dot(r,b)for r in Q]
            low,high=1,top-5
            for a,c in zip(alpha+[-sum(alpha)],beta+[top*den+1-sum(beta)]):
                # All six numerators are positive; the final inequality encodes the weight cap.
                if a>0:low=max(low,(-c)//a+1)
                elif a<0:high=min(high,(c-1)//(-a))
                elif c<=0:high=-1;break
            for t in range(low,high+1):
                u=tuple(a*t+c for a,c in zip(alpha,beta))
                if any(w%den for w in u):continue
                w=tuple(z//den for z in u)
                assert min(w)>0 and sum(w)<=top and tuple(dot(W[i],w)for i in ids)==b
                P.add(w)
    return P

def run(top,cap):
    G=[g for g in product(range(7),repeat=3) if next((x for x in g if x),0)==1]
    cache={};output=[]
    weights=build(top)
    for w in sorted(weights):
        ids=[i for i,c in enumerate(W) if dy(dot(c,w))]
        assert len(ids)>=5
        for g in G:
            if any(dot(z[3:],g)%7==0 for i,z in enumerate(Z)if i in ids):continue
            if g not in cache:cache[g]=compact_types(g)
            if not any(dy(u) and u<=cap for u in (dot(w,v)for v in cache[g])):
                output.append((sum(w),w,g))
    return len(weights),sorted(output)

if __name__=="__main__":
    top=int(argv[1]) if len(argv)>1 else 54
    cap=int(argv[2]) if len(argv)>2 else 1<<24
    count,ret=run(top,cap)
    if len(argv)>3:
        rr=[]
        for row in Path(argv[3]).read_text().splitlines():
            z=list(map(int,row.split()[1:]))
            rr.append((z[0],tuple(z[1:7]),tuple(z[7:])))
        assert ret==sorted(rr)
    print(count,len(ret))
    if cap>=1<<20 and top==54:
        assert count==2220 and len(ret)==24 and {q[0]for q in ret}=={36}
