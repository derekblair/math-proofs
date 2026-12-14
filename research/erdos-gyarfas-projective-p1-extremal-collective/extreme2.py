from ring2 import *
for i in (0,3):
 C=[j for j in J if (3-i) not in j[2]]
 for d in range(8,15):
  count=0
  for a in combinations_with_replacement(range(6),d-5):
   q=(0,1,0) if i==0 else (0,0,0)
   if not ok(q+(0,0)+a):continue
   lo=sum(I[x][0]for x in a);hi=sum(I[x][1]for x in a)
   for l,k,e,_ in C:
    L=l+k+sum((d-4+lo) if x==i else 4 for x in e)
    U=l+2*k+sum((d-4+hi) if x==i else 4 for x in e)
    if any(L<=p<=U for p in (4,8,16,32,64)):break
   else:count+=1
  assert count==0
  print('size-two extreme donor',i,d,'survivors',count)
