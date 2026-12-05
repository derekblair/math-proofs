#!/usr/bin/env python3
"""Universal signed cube-neighbor exact Eisenstein reduction with split primes 7 and 13."""
import argparse
from hashlib import sha256
from itertools import product
from math import gcd, isqrt
from sys import stdin

MODS=(2,3,4,5,7,8,9,11,13,19,27,31,49,81)
UNITS=((1,0),(0,1),(-1,-1))
RAMIFIED=((1,0),(1,-1))

def mul(z,t):
    a,b=z
    c,d=t
    return a*c-b*d,a*d+b*c-b*d

def conj(z):
    a,b=z
    return a-b,-b

def norm(z):
    a,b=z
    return a*a-a*b+b*b

def cubeco(a,b):
    return a**3+b**3-3*a*b*b,3*a*a*b-3*a*b*b

def splitopts(f):
    g=conj(f)
    return (1,0),f,mul(f,f),g,mul(g,g)

def form(u,v,a,b):
    return v*a**3+3*(u-v)*a*a*b-3*u*a*b*b+v*b**3

def divisors(n):
    return [d for d in range(1,n+1) if n%d==0]

def census():
    assert norm((1,-1))==3 and norm((3,1))==7 and norm((4,1))==13
    K=sorted({mul(mul(mul(e,rho),u),v) for e,rho,u,v in product(
        UNITS,RAMIFIED,splitopts((3,1)),splitopts((4,1)))})
    assert len(K)==150
    rejected=[]
    alive=[]
    for u,v in K:
        fails=[]
        for m in MODS:
            # First implementation: directly evaluate the binary cubic.
            ok=any(form(u,v,a,b)%m==m-1 for a in range(m) for b in range(m))
            # Second implementation: independently use exact ring multiplication.
            ok2=any(mul((u,v),mul(mul((a,b),(a,b)),(a,b)))[1]%m==m-1
                    for a in range(m) for b in range(m))
            assert ok==ok2
            if not ok:
                fails.append(m)
                break
        if fails:
            rejected.append((u,v,fails[0]))
            continue
        assert v
        # Constant and leading coefficient are v. Rational-root test.
        for n,d in product(divisors(abs(v)),repeat=2):
            if gcd(n,d)==1:
                assert form(u,v,n,d) and form(u,v,-n,d)
        alive.append((u,v))
    assert len(alive)==18 and len(rejected)==132
    return alive,rejected

def digest(rows):
    return sha256("".join(",".join(map(str,row))+"\n" for row in rows).encode()).hexdigest()

def synth(rows):
    print("default(parisizemax,1000000000);")
    print("K="+repr([list(z) for z in rows])+";")
    print("""{
for(i=1,#K,
  u=K[i][1]; v=K[i][2];
  P=v*x^3+3*(u-v)*x^2-3*u*x+v;
  if(!polisirreducible(P),error("unexpected reducibility"));
  T=thueinit(P,1);
  W=thue(T,-1);
  print("K|",u,"|",v,"|",#W);
  for(j=1,#W,print("POINT|",W[j][1],"|",W[j][2]));
  print("K-END")
);
print("CUBE-SPLIT-7-13-END");
}
quit;""")

def trial_primes(B):
    return [p for p in range(2,B) if all(p%d for d in range(2,isqrt(p)+1))]

def verify(rows,lines):
    lines=iter(lines)
    def line(): return next(lines).strip().split("|")
    ts=set()
    pts=0
    for u,v in rows:
        tag=line()
        assert tag[:-1]==["K",str(u),str(v)]
        n=int(tag[-1])
        assert n>=0
        W=set()
        for i in range(n):
            lst=line()
            assert len(lst)==3 and lst[0]=="POINT"
            a,b=map(int,lst[1:])
            assert (a,b) not in W and form(u,v,a,b)==-1
            W.add((a,b))
            t,c=mul((u,v),cubeco(a,b))
            assert c==-1 and t*t+t+1==norm((u,v))*norm((a,b))**3
            assert t**3-1==(t-1)*(t*t+t+1)
            if abs(t)>1:
                ts.add(t)
        assert line()==["K-END"]
        pts+=n
    assert line()==["CUBE-SPLIT-7-13-END"] and not list(lines)
    print("Certified output point count",pts)
    unknown=[]
    P=trial_primes(10**5)
    for t in sorted(ts):
        N=abs(t**3-1)
        witness=next(((p,1 if N%p**2 else 2) for p in P if N%p==0 and N%p**3),None)
        print(t,N,witness)
        if witness is None:
            unknown.append(t)
    print("Unresolved signed t (missing a low valuation witness)",unknown)
    return unknown

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("mode",choices=("census","gp","verify"))
    args=ap.parse_args()
    rows,eliminated=census()
    if args.mode=="gp":
        synth(rows)
    else:
        print("Census",len(rows),len(eliminated),digest(rows),digest(eliminated))
        if args.mode=="verify":
            verify(rows,stdin)
