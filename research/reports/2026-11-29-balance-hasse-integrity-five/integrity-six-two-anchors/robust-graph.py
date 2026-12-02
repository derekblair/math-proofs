from importlib.machinery import SourceFileLoader
from itertools import combinations
import json
P=SourceFileLoader('l','local-types.py').load_module()
def join(A,B):
 n=len(A)
 f=lambda x:(x&3)|((x&~3)<<(n-2))
 C=list(A)+[f(x) for x in B[2:]]
 C[0]|=f(B[0]);C[1]|=f(B[1])
 for k in range(len(C)):
  for j in range(len(C)):
   if C[j]>>k&1:C[j]|=C[k]
 assert not any(C[j]>>j&1 for j in range(len(C)))
 return C

for e,T in enumerate(json.load(open('local-types.json'))):
 A=[set() for _ in T];bad=0
 for i,j in combinations(range(len(T)),2):
  if P.vg(join(T[i],T[j])):bad+=1;continue
  A[i].add(j)
 print(e,len(T),'very-good-pruned',bad,'remaining pairs',sum(map(len,A)),flush=True)
 with open(f'edgebase{e}.txt','w') as f:
  print(len(T),sum(map(len,A)),file=f)
  for D in T:print(len(D),*D,file=f)
  for i,L in enumerate(A):
   for j in sorted(L):print(i,j,file=f)
