from vi5_two_anchor_robust import *
from collections import defaultdict

def conditional(V,C):
 n=len(V); allv=(1<<n)-1
 P=[sum(1<<a for a,b in C if b==j) for j in V]
 pair=[(a,b) for a,b in combinations(V,2) if (a,b) not in C and (b,a) not in C]
 if not pair:return False
 tables={}
 pos=[0]*n
 free=[sum(1<<a for a in V if not P[a] & ~mask) & ~mask for mask in range(1<<n)]
 def walk(I,r):
  if I==allv:
   key=pos[0],pos[1]
   if key not in tables:tables[key]=[0,[0]*len(pair)]
   row=tables[key];row[0]+=1
   for i,(a,b) in enumerate(pair):row[1][i]+=pos[a]<pos[b]
   return
  bitset=free[I]
  while bitset:
   b=bitset&-bitset;bitset^=b
   pos[b.bit_length()-1]=r
   walk(I|b,r+1)
 walk(0,0)
 return any(all(n<=3*v[i]<=2*n for n,v in tables.values()) for i in range(len(pair)))

def get_graph(ordered):
 C=[]
 for k in (1,2,3):
  T=types(k,ordered)
  F=[(k,H) for H in T if not robust(tuple(range(k+2)),set(H)) and not conditional(tuple(range(k+2)),set(H))]
  print(ordered,k,len(T),len(F),flush=True)
  C+=F
 adj=[0]*len(C)
 for i,j in combinations(range(len(C)),2):
  W,D=assemble([C[i],C[j]],ordered)
  if not robust(W,D) and not conditional(W,D):
   adj[i]|=1<<j
 return C,adj

def calc(C,adj):
 h=Counter()
 def go(W,X):
  h[len(W)]+=1
  while X:
   i=(X&-X).bit_length()-1;X^=1<<i
   go(W+(i,),X&adj[i])
 go((),(1<<len(C))-1)
 return h

if __name__=='__main__':
 for ordered in (False,True):
  C,adj=get_graph(ordered)
  print(ordered,len(C),sum(a.bit_count() for a in adj),calc(C,adj),flush=True)
