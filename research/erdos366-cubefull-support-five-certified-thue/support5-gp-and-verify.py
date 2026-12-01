#!/usr/bin/env python3
"""Generate or independently check the exact support-5 PARI/GP transcript."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
from functools import lru_cache
from math import gcd, isqrt, prod
from sys import stdin

PRIMES=(2,3,5,7,11)

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

MODS=(9,27,81,243,5,7,49,343,11,13,121,169,8192)+tuple(
    p for p in range(19,600) if p%3==1 and prime(p))

def rad(n):
    return prod(p for p in PRIMES if n%p==0)

def orbit_product():
    """Independent Cartesian digit implementation for verification."""
    for digits in product(range(5),repeat=len(PRIMES)):
        q=prod(p**a for p,a in zip(PRIMES,digits) if a in (1,2))
        r=prod(p**(b-2) for p,b in zip(PRIMES,digits) if b in (3,4))
        if q<=r:
            yield q,r

def orbit_tree():
    rows=[(1,1)]
    for p in PRIMES:
        rows=[v for q,r in rows for v in ((q,r),(q*p,r),(q*p*p,r),(q,r*p),(q,r*p*p))]
    return ((q,r) for q,r in rows if q<=r)

@lru_cache(None)
def cubes_mod(m):
    return frozenset(pow(x,3,m) for x in range(m))

@lru_cache(None)
def coefficient_cubes(c,m,bit):
    v={c*x%m for x in cubes_mod(m)}
    return sum(1<<x for x in v) if bit else frozenset(v)

def normalized(q,r):
    D=q*r*r
    d=prod(p for p in PRIMES if D%(p**3)==0)
    D0=D//d**3
    assert D0>1 and q*r*r==d**3*D0 and all(D0%(p**3) for p in PRIMES)
    return D0,q,r,d

def census(mode):
    bit=mode=="gp"
    rows=orbit_tree() if bit else orbit_product()
    counts=Counter()
    survive=[]
    excluded=[]
    for q,r in rows:
        R=q*r
        assert q<=r and gcd(q,r)==1 and all(R%(p**3) for p in PRIMES)
        if R%11!=0:
            counts["prior support4"]+=1
        elif R<=(790 if R%2 else 6324):
            counts["Mordell"]+=1
        elif q==1:
            # The only allowed prime 1 mod 3 is 7. Covered by the separate
            # exact signed negative-Mordell theorem, regardless of R.
            assert tuple(p for p in PRIMES if p%3==1)==(7,)
            counts["signed cube theorem"]+=1
        else:
            A,B=q*rad(q)**3,r*rad(r)**3
            bad=0
            for m in MODS:
                a,b=coefficient_cubes(A%m,m,bit),coefficient_cubes(B%m,m,bit)
                fail=not (a & ((b<<1)|(b>>(m-1)))) if bit else all((v-1)%m not in b for v in a)
                if fail:
                    bad=m
                    break
            if bad:
                counts["congruence"]+=1
                excluded.append((q,r,bad))
            else:
                survivor=min(normalized(q,r),normalized(r,q))
                survive.append(survivor)
                counts["Thue"]+=1
    assert counts=={"prior support4":313,"Mordell":306,"signed cube theorem":102,"congruence":753,"Thue":89}
    assert len(set(survive))==89 and len({d0 for d0,*_ in survive})==41
    return sorted(survive),sorted(excluded),counts

def dig(s):
    return sha256("".join(",".join(map(str,row))+"\n" for row in s).encode()).hexdigest()

def emit_gp(rows):
    group=defaultdict(list)
    for D0,q,r,d in rows:
        group[D0].append([q,r,d])
    G=[[D0,C] for D0,C in group.items()]
    print("default(parisizemax,1000000000);")
    print("G="+repr(G)+";")
    print("""{
for(h=1,#G,
  D0=G[h][1]; C=G[h][2];
  P=x^3-D0;
  if(!polisirreducible(P), error("reducible polynomial"));
  T=thueinit(P,1);
  print("FIELD|",D0,"|",#C);
  for(i=1,#C,
    q=C[i][1]; r=C[i][2]; d=C[i][3];
    if(q*r^2!=D0*d^3, error("normalization mismatch"));
    forstep(s=-1,1,2,
      W=thue(T,s*r^2);
      print("CASE|",D0,"|",q,"|",r,"|",d,"|",s,"|",#W);
      for(j=1,#W,print("POINT|",W[j][1],"|",W[j][2]));
      print("CASE-END")
    )
  );
  print("FIELD-END")
);
print("SUPPORT5-END");
}
quit;""")

def verify(rows,lines):
    group=defaultdict(list)
    for D0,q,r,d in rows:
        group[D0].append((q,r,d))
    lines=iter(lines)
    def line():
        return next(lines).strip().split("|")
    totals=Counter()
    good=[]
    for D0,C in group.items():
        assert line()==["FIELD",str(D0),str(len(C))]
        for q,r,d in C:
            Ws={}
            for s in (-1,1):
                tag=line()
                assert tag[:-1]==["CASE",*map(str,(D0,q,r,d,s))]
                count=int(tag[-1])
                assert count>=0
                W=set()
                for _ in range(count):
                    p=line()
                    assert len(p)==3 and p[0]=="POINT"
                    X,Y=map(int,p[1:])
                    assert (X,Y) not in W
                    W.add((X,Y))
                    assert X**3-D0*Y**3==s*r*r
                    if X<=0 or Y<=0 or X%r or Y%d:
                        continue
                    totals["positive model points"]+=1
                    a,b=Y//d,X//r
                    U,V=q*a**3,r*b**3
                    assert V-U==s
                    if a%rad(q)==0 and b%rad(r)==0:
                        good.append((min(U,V),max(U,V),q,r,a,b))
                assert line()==["CASE-END"]
                totals["cases"]+=1
                totals["equation points"]+=len(W)
                Ws[s]=W
            assert Ws[-1]=={(-X,-Y) for X,Y in Ws[1]}
        assert line()==["FIELD-END"]
        totals["fields"]+=1
    assert line()==["SUPPORT5-END"] and not list(lines)
    assert totals["fields"]==41 and totals["cases"]==178
    print("Verified transcript",dict(totals),"3-full pairs",good)

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("mode",choices=("gp","census","verify"))
    args=ap.parse_args()
    rows,excluded,counts=census(args.mode)
    if args.mode=="gp":
        emit_gp(rows)
    else:
        other,ex2,ct2=census("gp")
        assert (rows,excluded,counts)==(other,ex2,ct2)
        print(dict(counts),"moduli",len(MODS),"case SHA",dig(rows),"elimination SHA",dig(excluded))
        if args.mode=="verify":
            verify(rows,stdin)
