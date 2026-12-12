from math import comb
C=[0,1,2,4,6,8,10,12,14,16,18,21,22,24,26,28,31,41]
def parts(n,l=1):
 if not n:yield ()
 else:
  for b in range(l,n+1):
   for A in parts(n-b,b):yield (b,)+A
def need(A):
 q=c=0
 for b in sorted(A,reverse=True):c=max(c,q+C[b]);q+=b
 return c
table={9:[10],10:[11],11:[11,12],12:[11,12,13],13:[12,13,14],14:[13,14,15],15:[13,14,15,16],16:[14,15,16,17]}
open_=normal=0; protection=[]; special=[]
for e in range(1,17):
 D=8+e
 for P in parts(e):
  if len(P)>8:continue
  B=tuple(b+1 for b in P)
  Q=B+(1,)*(8-len(B)); assert sum(Q)==D
  if need(Q)<=D:normal+=1;continue
  b=B[-1]
  if b in table.get(e,[]):
   assert (D-b)>=7 and need(B[:-1])<=6
   protection.append((e,B))
   open_+=(b==17)
  else:special.append((e,B))
assert (normal,len(protection),open_,special)==(762,30,1,[(16,(3,)*8),(16,(9,9))])
assert protection[-1]==(16,(17,))
print("NORMAL",normal,"PROTECTION",len(protection),protection,"SPECIAL",special,"HIGH-B17-ONLY",open_)
