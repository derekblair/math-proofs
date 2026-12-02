from itertools import product

def brute(s):
 I=tuple((l,h)for l in range(s+1)for h in range(l+1,s+2))
 n=len(I);choices=[tuple(j for j,(r,t) in enumerate(I) if l<=r<h<=t) for l,h in I]
 counts=[0,0,0]
 for w in product(*(tuple([-2,-1]+list(C)) for C in choices)):
  occ=[z for z in w if z>=0]+[i for i,z in enumerate(w) if z==-1]
  if len(set(occ))!=len(occ):continue
  counts[0]+=1
  for mode in (1,2):
   good=True
   for i,t in enumerate(w):
    if t!=-1:continue
    l,h=I[i]
    covered=set()
    for j,(a,b) in enumerate(I):
     if j!=i and l<=a and b<=h and (w[j]==j or (mode==2 and w[j]==-1)):
      covered.update(range(a,b))
    if len(covered)==h-l:good=False;break
   counts[mode]+=good
 return counts
for s in (1,2):print(s,brute(s))
