from exactfive import *
def maxpairs(A,B):
 M=(1<<len(B))-1
 masks=[sum(1<<i for i,y in enumerate(B) if not any(d(x+y+j) for j in (6,8,9))) for x in A]
 Q={M}
 for k in masks:Q|={q&k for q in Q}
 for q in Q:
  X=tuple(a for a,k in zip(A,masks) if q&k==q)
  Y=tuple(y for i,y in enumerate(B) if q>>i&1)
  assert all(not d(x+y+j) for x in X for y in Y for j in (6,8,9))
  if test(X,Y,25,31):yield X,Y
def run():
 A=universe(25);B=universe(31)
 for cap,c in [(25,1),(28,4),(30,7)]:
  C=sorted(set(maxpairs(A,[y for y in B if y<=cap])))
  assert len(C)==c
  if cap==25:assert len(C)==1 and 4 not in C[0][1]
  print('cap',cap,'profiles',len(C))
  with open(f'cap{cap}.txt','w') as f:
   for x,y in C:print(x,y);print(*y,file=f)
if __name__=='__main__':run()
