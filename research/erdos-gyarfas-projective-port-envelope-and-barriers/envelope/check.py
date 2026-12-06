from functools import lru_cache
def cap(d,f):
 return max(j for j in range((d+f)//2+1) if not any(2*d-j<=k<=3*d-2*j for k in (4,8,16)))
@lru_cache(None)
def parts(m,e,lo=0):
 if m==0:return ((),) if e==0 else ()
 return tuple((x,)+a for x in range(lo,e//m+1) for a in parts(m-1,e-x,x))
def prof(T,f):
 S=[]
 for B in (range(3) if f==2 else [0]):
  for I in range(1 if B else min(2*f,T)+1):
   for J in range(B+1):
    K=min(1,J) # use the largest possible value for a necessary condition
    demand=2*T-K+((3*f-2*B) if B else 2*f)
    C=8*T-20+2*(I+B)
    for m in range(1,C//7+1):
     if m<=2 and I+J<2*T-2:continue
     if min(m*(m-1),6*m-6)<3*T-2*(I+J):continue
     for E in range((C-7*m)//3+1):
      if m+2*E<demand or 6*m+4*E>9*T-30+4*I+3*J:continue
      P=6-3*T+3*m+E
      if P<0:continue
      for es in parts(m,E):
       ds=tuple(9+e for e in es)
       if max(ds)>=T+B+m+P:continue
       if sum(cap(d,f) for d in ds)<demand or sum(d//2 for d in ds)<3*T-I-J:continue
       S.append((B,I,J,m,E,ds))
 return S

first = []
for f,limit in enumerate((11,10,10)):
 for T in range(4,limit+1):
  assert not prof(T,f), (T,f)
 p=prof(limit+1,f)
 first.append(len(p))
 if not f:
  assert p==[(0,0,0,7,9,(10,10,10,10,10,10,12))]
print("first profile counts",first)
assert [x[-1] for x in prof(13,0)]==[(9,10,10,10,10,10,11,11),(10,10,10,10,10,10,10,11)]
print("T=13 f=0: two degree multisets, parity leaves exactly one")
