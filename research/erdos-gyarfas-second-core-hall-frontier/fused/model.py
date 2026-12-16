from collections import Counter
from stars import STAR_TYPES

def model(N,chi,b):
 F=N//2+chi; C=[]; raw=STAR_TYPES; Y=[]
 for d in range(3,F):
  for u in range(min(d,b)+1):
   for s in range(d-u+1):
    m=d-u-s
    if d==3 and s==0:continue
    for k in range(s+1):
     if any(d+m+2*s+k<=p<=d+2*m+6*s for p in (4,8,16,32)):continue
     C.append((d,u,m,s,k))
 CS=set(C)
 for lst in raw:
  if all(not f[0] or f in CS for f in lst):Y.append(Counter(lst))
 A=[]; B=[]; EC=[]; D=[]
 def add(fn,constant,ineq=False,y=None):
  row=[fn(*x) for x in C]+[0 if y is None else y(Yi) for Yi in Y]
  if ineq:EC.append(row);D.append(constant)
  else:A.append(row);B.append(constant)
 add(lambda *x:1,F);add(lambda d,*x:d,3*N);add(lambda d,u,*x:u,3*b);add(lambda d,u,m,s,k:s-3*k,0)
 add(lambda d,u,*x:(d if u==0 and d<=8 else -((d-u)//2)),0,True)
 add(lambda d,u,*x:(d if d==5 and u==0 else -((d-u)//2) if u>0 or d>=9 else 0),0,True)
 add(lambda *x:0,b,y=lambda Y:1)
 for x in C:
  d,u,m,s,k=x
  if not u or d>=9:continue
  add(lambda *z:u if z==x else 0,0,y=lambda Y:-Y[x])
 add(lambda d,u,*z:u if d>=9 else 0,0,y=lambda Y:-Y[(0,0,0,0,0)])
 return A,B,EC,D,len(C)+len(Y), C,Y

