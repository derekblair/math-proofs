"""Independent exact verifier for the atom-column Farkas packets.
No scipy; all certificate arithmetic is rational or guarded integer.
"""
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import sys,json
import numpy as np
from model import K,cases as global_cases,types,w
from disk_model import cases as disk_cases

mode, table, cert=sys.argv[1:]
profile={k:set() for k in K}
for ln in Path(table).read_text().splitlines():
 if ' centered ' in ln:
  degree=int(ln.split()[0]);continue
 word=list(map(int,ln.split(':')[0].split()))
 assert tuple(word)==tuple(sorted(word))
 assert len(word)==degree and not set(word)-set(K)
 row=tuple(word.count(a)for a in K)
 assert row not in profile[degree];profile[degree].add(row)
M=len(K)
assert [len(profile[k])for k in K]==[1269,4665,9210,46032,106459,151201,76,60,73,86,60,84,86]
for i,k in enumerate(K):
 for j,a in enumerate(K):assert types[i*M+j] == (k,tuple(k*int(b==a)for b in K))
P=[np.asarray(sorted(profile[k]),dtype=np.int64)for k in K]
C={}
for line in Path(cert).read_text().splitlines():
 k,v=json.loads(line);k=tuple(k) if isinstance(k,list) else k
 assert k not in C
 C[k]=v
gen=disk_cases() if mode=='disk' else ((k,U+[[-x for x in w]],B+[-26],E,S)for k,U,B,E,S in global_cases())
n=0
for key,U,B,E,S in gen:
 n+=1
 allRows=U+E;rhs=B+S;r=C.pop(key);Y={}
 for j,a in r:
  assert type(j) is int and 0<=j<len(allRows) and j not in Y
  Y[j]=F(a)
 assert all(a>=0 for j,a in Y.items() if j<len(U))
 assert sum(a*rhs[j] for j,a in Y.items())<=-1
 Q=lcm(*(x.denominator for x in Y.values()))
 whole={j:int(q*Q) for j,q in Y.items()}
 A=[sum(int(allRows[j][i])*a for j,a in whole.items()) for i in range(len(allRows[0]))]
 assert min(A[M*M:])>=0
 for i,k in enumerate(K):
  c=A[i*M:(i+1)*M]
  assert max(map(abs,c))*k < 2**62  # No overflow in any integer product or partial sum.
  assert int(np.min(P[i]@np.array(c,dtype=np.int64)))>=0
assert not C
print(mode,n,'exact Farkas certificates, all 319361 profile columns verified')
