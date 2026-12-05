"""Exact integer check of four-domain occupancy certificates. No crypto operations."""
from itertools import combinations
I=range(4)
C,F=64,6
def expected(u):
 if u<70:return None
 if u<=75:return 217
 if u<=80:return 216
 if u<=91:return 456-3*u
 if u<=151:return (457-u)//2
 return 152

def equit(n,r=4):return [n//r+(i<n%r) for i in range(r)]

def build(u):
 m=expected(u)
 if m is None:return None
 if u<=75:
  return [64,64,64,1],{(0,1,2):63,(0,1,2,3):7}
 if u<=80:
  return [64,64,32,32],{(0,1,2):35,(0,1,3):35,(2,):3,(3,):3}
 if u<=91:
  x=456-5*u
  a=equit(x)
  k=[222-2*u-i for i in a]
  return k,{**{e:u-76 for e in combinations(I,2)},**{tuple(v for v in I if v!=i):a[i] for i in I}}
 k=equit(m-24)
 w={e:sum(k[i] for i in e)-C for e in combinations(I,2)}
 for i in I:w[(i,)]=k[i]+F-sum(v for e,v in w.items() if i in e and len(e)==2)
 return k,w

def confirm(u):
 p=build(u)
 if p is None:return
 k,w=p
 assert all(v>=0 for v in w.values())
 n=[sum(v for e,v in w.items() if i in e) for i in I]
 assert all(n[i]==k[i]+F for i in I)
 assert sum(w.values())<=u
 assert sum(n)==expected(u)
 for i,j in combinations(I,2):
  s=sum(v for e,v in w.items() if i in e and j in e)
  assert k[i]+k[j]-min(k[i],k[j],s)>=C
 return k,n,sum(w.values())

if __name__=='__main__':
 for u in range(201):confirm(u)
 for u in (69,70,75,76,80,81,90,91,92,130,151,152,200):
  print(u,expected(u),confirm(u))
