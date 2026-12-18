from itertools import combinations,product
E=((0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,3),(2,4))
def table(n,E):
 V={}
 for o in range(1<<len(E)):
  head=[(u,v)[(o>>i)&1] for i,(u,v) in enumerate(E)]
  for x in range(1<<n):
   if not x&1 or x&2:continue
   count=[0]*n
   for (u,v),h in zip(E,head):
    if (x>>u^x>>v)&1:count[h]+=1
   if not any(y>(1 if i<2 else 2) for i,y in enumerate(count)):break
  else:
   r=0
   for h in head:r^=1<<h
   V.setdefault(r,o)
 return V
def parity_switch(n,E):
 d=3
 for u,v in E:d^=1<<u|1<<v
 return d
C=table(5,E)
assert sorted(C)==[x for x in range(32) if x.bit_count()%2==0]
def old_small():
 old=[]
 for n in range(2,6):
  K=list(combinations(range(n),2))
  for z in range(min(7,len(K))+1):
   for G in combinations(K,z):
    if (0,1) not in G:continue
    T={0}
    for _ in range(n):
     for a,b in G:
      if a in T or b in T:T.update((a,b))
    if len(T)!=n:continue
    A=set(table(n,G));d=parity_switch(n,G)
    assert len(A|{a^d for a in A}) < 2**(n-1)
    old.append((n,G))
 return len(old)
if __name__=='__main__':
 print('direct parity certificate',sorted(C.items()))
 print('checked connected <=7-edge <=5-mark signatures with target edge present:',old_small())
