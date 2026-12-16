from pathlib import Path
def component_sizes(base,mask):
 A=[set()for _ in range(27)]
 for i,R in enumerate(base):
  if mask>>i&1:
   for t in R:
    for p in t:A[p].update(t)
 U=set(range(27));S=[]
 while U:
  C={min(U)};V=list(C)
  for p in V:
   for q in A[p]-C:C.add(q);V.append(q)
  S.append(len(C));U-=C
 return sorted(S)

