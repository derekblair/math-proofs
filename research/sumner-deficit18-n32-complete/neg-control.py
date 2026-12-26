from itertools import combinations_with_replacement
from collections import defaultdict
from subprocess import check_output
import json
def cap(b,l):
 if b<=2:return b
 if l==2:return b+(b in (3,5,7))
 u=min(2*b-2,(3*(b+l)+1)//2-2,(9*b-5*l-8)//2)
 if l==3 and b>=5:u=min(u,b+1)
 return u
T=[]
for b in range(1,11):
 for l in range(1,max(1,b-1)+1):
  options=([cap(b,l)] if l>=2 else [])+([cap(b,l+1)] if l<=max(1,b-2) else [])
  T.append((b,l,max(options)-b if b>=2 else 0))
T.sort(key=lambda t:(-t[2],t[0],t[1]))
S=defaultdict(lambda:-1); partitions=0
def walk(i,q,M,L,W):
 global partitions
 if M:
  partitions+=1
  S[M,L]=max(S[M,L],W-M)
 for j in range(i,len(T)):
  b,l,s=T[j]
  if M+b<=10:walk(j,q+b,M+b,L+l,max(W,q+b+s))
walk(0,0,0,0,0)
J=json.loads(check_output(['node','-e',"""const f=require('./neg-refine');let a={};for(let m=1;m<=10;m++)for(let l=1;l<=m;l++)a[m+','+l]=f(m,l);console.log(JSON.stringify(a));"""],text=True))
assert J=={f'{m},{l}':d for (m,l),d in S.items()}
print('Independent direct queue over',partitions,'negative type multisets verifies every one of',len(J),'mass/leaf offsets.')
