"""Exact integer occupancy construction for C>=12 and 0<=2f<=C."""
from itertools import combinations
I=tuple(range(4))
E=tuple(combinations(I,2))
def eq(n):return [n//4+(i<n%4) for i in I]
def build(C,f,U):
 assert C>=12 and 0<=2*f<=C
 B=6*C+12*f
 A=3*C+4*f
 M0=max(2*C+(C%2)+4*f,(B-U+1)//2,B-3*U)
 if U<C+f:return None
 if U<C+2*f:
  return [C,C,C,1],{(0,1,2):C-1,(0,1,2,3):f+1}
 if A<=M0:
  n=C//2+f
  p=(C+f)//2
  return [C,C,C//2,C-C//2],{(0,1,2):p,(0,1,3):C+f-p,(2,):n-p,(3,):C-C//2+f-(C+f-p)}
 if M0==B-3*U:
  a=eq(B-5*U)
  k=[3*C+5*f-2*U-z for z in a]
  return k,{**{e:U-C-2*f for e in E},**{tuple(v for v in I if v!=i):a[i] for i in I}}
 k=eq(M0-4*f)
 A=3*C+f-sum(k)
 W={e:sum(k[i] for i in e)-C for e in E}
 bad=[i for i in I if k[i]>A]
 if bad:
  assert len(bad)<=3
  t=tuple(sorted((bad+[i for i in I if i not in bad])[:3]))
  W[t]=1
  for e in combinations(t,2):W[e]-=1
 for i in I:W[(i,)]=k[i]+f-sum(v for e,v in W.items() if i in e)
 return k,W

def check(C,f,U):
 B=6*C+12*f
 v=build(C,f,U)
 if U<C+f:
  assert v is None
  return
 k,W=v
 assert all(x>0 for x in k) and min(W.values())>=0,(C,f,U,k,W)
 n=[sum(v for e,v in W.items() if i in e) for i in I]
 assert n==[x+f for x in k] and sum(W.values())<=U,(C,f,U,k,W)
 opt=3*C+1+4*f if U<C+2*f else min(3*C+4*f,max(2*C+(C%2)+4*f,(B-U+1)//2,B-3*U))
 assert sum(n)==opt,(C,f,U,k,W)
 for i,j in E:
  s=sum(v for e,v in W.items() if i in e and j in e)
  assert k[i]+k[j]-min(s,k[i],k[j])>=C,(C,f,U,k,W)
 return any(len(e)==3 and x and e not in ((0,1,2),(0,1,3)) for e,x in W.items())

count=0
for C in range(12,101):
 for f in range(C//2+1):
  for U in range(C+f-1,2*C+4*f+4):
   check(C,f,U);count+=1
print(count,'exact occupancy constructions')
