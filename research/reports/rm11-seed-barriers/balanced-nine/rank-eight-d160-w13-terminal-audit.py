#!/usr/bin/env python3
"""Audit pinned full-rank W13 scalar-screen registrations and finished runs."""
from pathlib import Path
from collections import Counter
from hashlib import sha256
import re,sys
p=Path(sys.argv[1])
T=Counter()
M=Counter()
for l in (p/'manifest').read_text().splitlines():
 s,k,a,b,c,d=map(int,l.split())
 x=p/('-'.join(map(str,(s,k,a,b,c,d)))+'.out')
 if not x.is_file():
  M[s]+=1
  continue
 raw=x.read_bytes()
 h=raw.decode()
 assert h.startswith(f'total=13 size={s} k={k} e1={a} e2={max(0,b)} signs={c},{d} ')
 A=[(int(i),int(j),int(m)) for i,j,m in re.findall(r'^p=(\d+) budget=(\d+) means=(\d+)$',h,re.M)]
 assert [i for i,_,_ in A]==list(range(1+int(0<k<13)))
 assert all(m==0 for _,_,m in A) and not re.search(r'^live ',h,re.M)
 T[s]+=1
 print('terminal',x.name,A,sha256(raw).hexdigest())
print('terminal',sorted(T.items()),sum(T.values()),'other',sorted(M.items()),sum(M.values()))
