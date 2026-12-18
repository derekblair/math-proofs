#!/usr/bin/env python3
"""Universal signed cube-neighbor Eisenstein reduction for vetted split-prime sets."""
import argparse
from hashlib import sha256
from itertools import product
from math import gcd, isqrt, prod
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
    return sorted({e for d in range(1,isqrt(n)+1) if n%d==0 for e in (d,n//d)})

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def representation(p):
    assert prime(p) and p%3==1
    top=isqrt(4*p//3)+2  # from (b-a/2)^2+3a^2/4 = p
    a,b=next((a,b) for a in range(1,top+1) for b in range(1,a) if norm((a,b))==p)
    pi=(a,b)
    assert norm(pi)==norm(conj(pi))==p
    e=UNITS+tuple((-u,-v) for u,v in UNITS)
    assert not any(mul(z,pi)==conj(pi) for z in e)
    return pi

def rprod(L):
    v=(1,0)
    for z in L:
        v=mul(v,z)
    return v

def raw_multipliers(primes):
    P=[representation(p) for p in primes]
    A=sorted({rprod(factors) for factors in product(UNITS,RAMIFIED,*(splitopts(pi) for pi in P))})
    B=[]
    for e in UNITS:
        for rho in RAMIFIED:
            S=[mul(e,rho)]
            for pi in P:
                new=[]
                for z in S:
                    new.append(z)
                    for eta in (pi,conj(pi)):
                        a=z
                        for exp in range(1,3):
                            a=mul(a,eta)
                            new.append(a)
                S=new
            B+=S
    assert A==sorted(B) and len(A)==6*5**len(P)
    return A

def census(primes):
    K=raw_multipliers(primes)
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
    assert len(alive)+len(rejected)==len(K)
    return alive,rejected

def digest(rows):
    return sha256("".join(",".join(map(str,row))+"\n" for row in rows).encode()).hexdigest()

def synth(rows,marker):
    print("default(parisizemax,1000000000);")
    print("K="+repr([list(z) for z in rows])+";")
    print('MARK="'+marker+'";')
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
print(MARK);
}
quit;""")

def trial_primes(B):
    S=bytearray([1])*B
    S[:2]=bytes(2)
    for p in range(2,isqrt(B-1)+1):
        if S[p]:
            start=p*p
            S[start::p]=bytes((B-1-start)//p+1)
    return [p for p in range(2,B) if S[p]]


def verify(rows,lines,marker,B):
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
    assert line()==marker.split("|") and not list(lines)
    print("Certified output point count",pts)
    unknown=[]
    P=trial_primes(B)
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
    ap.add_argument("--split",default="7,13,19,31")
    ap.add_argument("--witness-bound",type=int,default=100000)
    args=ap.parse_args()
    primes=tuple(map(int,args.split.split(",")))
    if not (1<=len(primes)<=6 and tuple(sorted(set(primes)))==primes and
            all(7<=p<=10000 and prime(p) and p%3==1 for p in primes)):
        ap.error("--split expects increasing distinct primes 1 mod 3, at most 6, each ≤10000")
    if not 3<=args.witness_bound<=10**7:
        ap.error("--witness-bound must be between 3 and 10000000")
    marker="CUBE-SPLIT-END|" + ",".join(map(str,primes))
    rows,eliminated=census(primes)
    if args.mode=="gp":
        synth(rows,marker)
    else:
        print("Census",primes,len(rows),len(eliminated),digest(rows),digest(eliminated))
        if args.mode=="verify":
            raise SystemExit(bool(verify(rows,stdin,marker,args.witness_bound)))
