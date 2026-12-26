#!/usr/bin/env python3
"""Apply the quadratic-residue sign test at lengths 27 and 25."""
from pathlib import Path
from runpy import run_path
p=Path(__file__).parent
solve=run_path(str(p/'rank-eight-d162-few-flips-unpaired-moments.py'))['solve']
G={1-v for v in (0,16,32,64,128,256,-16,-32,-64,-128)}
for n,a,b,expect in [(27,9,10,(770,313,52)),(25,9,9,(11,6,47))]:
 add=n%4==3
 f=lambda w:-(-1)**((w*(w-1)//2)+(w if add else 0))
 assert all(f(w)==f(n-w) for w in range(n+1))
 beta=tuple(f(j) for j in range(a,(n+1)//2))
 V=solve(n,a,255,b)
 W=[v for v in V if (q:=sum(s*x for s,x in zip(beta,v))) in G and
    (q!=-255 or all(s<0 or not x for s,x in zip(beta,v)))]
 m=min(sum(v[:b-a+1]) for v in W)
 assert (len(V),len(W),m)==expect
 print('length',n,'old profiles',len(V),'mod4 profiles',len(W),'short shelf minimum',m,'beta',beta)
 if n==27:
  assert m-78//2==13
  print('at least 13 size 9 or 10 with at most one correction pair')
 else:
  print('test alone weaker than the prior 55-nine-site bound')
