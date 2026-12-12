from itertools import combinations
from math import gcd
from collections import defaultdict,Counter
n=27
U=set(range(1,14))-{9}; U=sum(1<<i for i in U)
tr=lambda t,b:tuple(sorted((i+b)%n for i in t))
sign=lambda d: min(d%n,-d%n)
canon=lambda t:min(tr(t,-i) for i in t)
row=[]
for s in combinations(range(1,n),2):
 t=(0,)+s
 if t!=canon(t):continue
 ds={sign(a-b) for a,b in combinations(t,2)}
 if len(ds)==3 and 9 not in ds:row.append((sum(1<<i for i in ds),t))
ats=defaultdict(list)
for ds,t in row:
 for i in range(1,14):
  if ds>>i&1:ats[i].append((ds,t))
def sol(U, path):
 if not U:
  yield tuple(sorted(path));return
 i=(U&-U).bit_length()-1
 for ds,t in ats[i]:
  if ds&U==ds:yield from sol(U^ds,path+[t])
F=set(sol(U,[]));v=0
print('labelled difference families',len(F))
while F:
 c=min(F)
 def mul(a):
  return tuple(sorted(canon(tuple(a*i%n for i in t)) for t in c))
 O={mul(a) for a in range(1,n) if gcd(a,n)==1}
 assert O<=F;F-=O
 B=[tuple(sorted(tr((0,9,18),i)))for i in range(9)]+[tr(t,i)for t in c for i in range(27)]
 assert Counter(e for t in B for e in combinations(t,2))==Counter(combinations(range(27),2))
 f=f'cyclic{v}.sts'; v+=1
 print(f,c,'orbit',len(O))
 open(f,'w').write('\n'.join(' '.join(map(str,t)) for t in B)+'\n')
assert v==8
