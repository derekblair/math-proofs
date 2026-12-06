#!/usr/bin/env python3
"""Generate or independently check exact prime-family PARI/GP transcripts."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
from functools import lru_cache
from math import gcd, isqrt, prod
from sys import stdin

FAMILIES={
    "support5": ((2,3,5,7,11), (313,306,102,753,89),41,
        "dfa3c4d5576f7f4634e71a86046af72cfd9c226d66610d54ae3f6a82d8a674fe",
        "19ab7f85d2cf158f02077ca64c7cbc8559212f57a7b729869d0690f2c4c34445"),
    "support6": ((2,3,5,7,11,13), (1563,406,0,5258,586),231,
        "706fe21cabef306f3e75ffb40ccffd7a199af99d9a40e7f1a8de66e131c14572",
        "80830a91040661ccda7c3201640e224879dcbb3af0febe2de1bd555d3e2a4cc0"),
    "support7": ((2,3,5,7,11,13,17), (7813,408,425,27758,2659),668,
        "6ae367bee3210bde92aa6b0ff845e0023217bc3a91cbc682d28693dd653f9f85",
        "b6df68923deef4c66145dce83d8b3509888b7d544981a4a6bf3c4fcc923b88ea"),
}
LEDGER=("prior certified subset","Mordell","signed cube theorem","congruence","Thue")
PRIMES=FAMILIES["support7"][0]
NEW=PRIMES[-1]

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
    assert r%d==0 and r//d==rad(r) and (r*r)%d**3==0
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
        if R%NEW!=0:
            counts["prior certified subset"]+=1
        elif R<=(790 if R%2 else 6324):
            counts["Mordell"]+=1
        elif q==1 and all(p==7 or p%3!=1 or r%p for p in PRIMES):
            # Covered by the signed negative-Mordell theorem exactly if
            # no prime other than 7 congruent to 1 mod 3 actually divides r.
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

    return sorted(survive),sorted(excluded),counts

def dig(s):
    return sha256("".join(",".join(map(str,row))+"\n" for row in s).encode()).hexdigest()

def grouping(rows):
    d=defaultdict(list)
    for D0,q,r,scale in rows:
        d[D0].append([q,r,scale])
    return d

def shard_rows(rows, index, count):
    ds=sorted({D0 for D0,*_ in rows})
    kept=set(ds[index::count])
    return [z for z in rows if z[0] in kept]

def emit_gp(rows,mark):
    G=[[D0,C] for D0,C in grouping(rows).items()]
    print("default(parisizemax,1000000000);")
    print("G="+repr(G)+";")
    print('MARK="'+mark+'";')
    print("""{
for(h=1,#G,
  D0=G[h][1]; C=G[h][2];
  P=x^3-D0;
  if(!polisirreducible(P), error("reducible polynomial"));
  T=thueinit(P,1);
  print("FIELD|",D0,"|",#C);
  for(i=1,#C,
    q=C[i][1]; r=C[i][2]; d=C[i][3];
    if(q*r^2!=D0*d^3 || r%d!=0 || r^2%d^3!=0, error("normalization mismatch"));
    forstep(s=-1,1,2,
      W=thue(T,s*(r^2/d^3));
      print("CASE|",D0,"|",q,"|",r,"|",d,"|",s,"|",#W);
      for(j=1,#W,print("POINT|",W[j][1],"|",W[j][2]));
      print("CASE-END")
    )
  );
  print("FIELD-END")
);
print(MARK);
}
quit;""")

def verify(rows,lines,mark):
    group=grouping(rows)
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
                    assert X**3-D0*Y**3==s*(r*r//d**3)
                    rr=r//d
                    if X<=0 or Y<=0 or X%rr:
                        continue
                    totals["positive model points"]+=1
                    a,b=Y,X//rr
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
    assert line()==mark.split("|") and not list(lines)
    assert totals["fields"]==len(group) and totals["cases"]==2*len(rows)
    print("Verified transcript",mark,dict(totals),"3-full pairs",good)
    return totals,good

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("mode",choices=("gp","census","verify"))
    ap.add_argument("--family",choices=FAMILIES,default="support7")
    ap.add_argument("--shard",default="0/1",help="zero-based index/count; shards split cubic fields")
    args=ap.parse_args()
    i,n=map(int,args.shard.split("/"))
    if not (n>=1 and 0<=i<n):
        ap.error("expected --shard INDEX/COUNT with 0<=INDEX<COUNT")
    PRIMES,want,fields,sha_cases,sha_ex=FAMILIES[args.family]
    NEW=PRIMES[-1]
    if n>fields:
        ap.error("cannot shard more finely than the number of fields")
    rows,excluded,counts=census(args.mode)
    assert tuple(counts[k] for k in LEDGER)==want
    assert sum(counts.values())==(5**len(PRIMES)+1)//2
    assert len(set(rows))==want[-1] and len(grouping(rows))==fields
    assert (dig(rows),dig(excluded))==(sha_cases,sha_ex)
    selected=shard_rows(rows,i,n)
    mark=f"FULL-CUBE-NORMALIZED-END|{args.family}|{i}|{n}"
    if args.mode=="gp":
        emit_gp(selected,mark)
    else:
        other,ex2,ct2=census("gp")
        assert (rows,excluded,counts)==(other,ex2,ct2)
        print(args.family,dict(counts),"moduli",len(MODS),"case SHA",sha_cases,"elimination SHA",sha_ex)
        print("Shard",args.shard,"fields",len(grouping(selected)),"signed cases",2*len(selected),"shard SHA",dig(selected))
        if args.mode=="verify":
            verify(selected,stdin,mark)
