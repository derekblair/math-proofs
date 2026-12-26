from itertools import combinations,product
from collections import Counter
P={12,-4,-20,-36}
def chi(x,y):return 1-2*((x&y).bit_count()%2)
def H(a):return [sum(t*chi(y,x) for x,t in enumerate(a)) for y in range(len(a))]
expected={
 12:{('flip',5,6,84):1,('half',6,7,86):1},
 14:{('flip',5,7,92):20,('flip',5,7,68):6,('flip',5,6,84):1,('half',6,7,86):1},
 16:{('same',4,7,56):25,('flip',5,7,92):20,('same',5,7,80):20,('same',4,6,72):10,
     ('same',3,6,48):6,('flip',5,7,68):6,('flip',5,6,84):1,('half',6,7,86):1}}
for k in (12,14,16):
 C=Counter()
 n2=(k-2)//2
 ph0=lambda n:(-1)**(1+n2//2+n//2)
 for r in range(7):
  for m in range(r+1,min(7,1<<r)+1):
   S=[0]+[1<<j for j in range(r)]
   for E in combinations([x for x in range(1<<r) if x not in S],m-len(S)):
    for sg in product((1,-1),repeat=len(E)):
     v=[0]*(1<<r)
     for x in S:v[x]=1
     for x,t in zip(E,sg):v[x]=t
     a=[(((-1)**r*t+1)%3)-1 for t in H(v)]
     A=[(128>>r)*t for t in H(a)];w=(128>>r)*sum(t!=0 for t in a)
     for mode in ('same','flip','half'):
      if mode=='same' and (k<14 or max(map(abs,A))>(24 if k==14 else 48) or sum(abs(t)>24 for t in A)>k-14):continue
      if mode=='flip' and r!=5:continue
      if mode=='half' and r!=6:continue
      if mode!='half':
       if all(any((-1 if mode=='flip' else 1)*ph0(n)*(2*t-6*(k-2*n)) in P for n in range(n2%2,k+1,2)) for t in A):
        C[(mode,r,m,w)]+=1
        if k==14 and (mode,r,m,w)==('flip',5,7,68):
         B=H(a);assert B.count(13)==1 and B.count(-5)==6
         peak=B.index(13);lo=[y for y,t in enumerate(B) if t==-5]
         allow=lambda x:[i for i in range(k+1) if -ph0(i)*(8*x-6*(k-2*i)) in P and i%2==n2%2]
         assert allow(13)==[0] and allow(-5)==[10,12]
         for x,t in enumerate(a):
          if t*chi(x,peak)==-1:continue
          assert sum(chi(x,y^peak)<0 for y in lo)<=4
      elif all(any(abs(2*t-6*(k-2*n)) in (4,12,20,36) for n in range(1-n2%2,k+1,2)) for t in A):
       C[(mode,r,m,w)]+=1
 assert C==expected[k]
 print(k,C)
