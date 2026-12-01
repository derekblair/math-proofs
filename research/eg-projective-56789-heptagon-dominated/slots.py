from itertools import product
from collections import Counter
from motifs import motifs
A=[w for w,e in motifs]
def classify(w):
 if w.count('B')<2:return None
 W=w+w
 E=set(w)&{'O','N'}
 tag=next(iter(E),'all-B')
 for i,a in enumerate(w):
  b=w[(i+1)%9];p=w[(i-1)%9]
  if a==b=='P' or {a,b}=={'H','Q'}:return None
  if {a,b} in ({'B','H'},{'B','Q'},{'B','O'}):return None
  if a=='B' and p in 'PHQ' and b in 'PHQ':return None
 if any(v in W or v[::-1] in W for v in A):
  return tag,'fan'
 if tag=='all-B':raise AssertionError(w)
 if tag=='O':
  i=w.index('O')
  assert w[(i-1)%9]==w[(i+1)%9]=='P',w
  return tag,'two-P0-flanks'
 return tag,'same-color-N0-pair'
K=Counter()
for w in product('BPHQ',repeat=9):
 if (r:=classify(''.join(w))) is not None:K[r]+=1
for t in ('O','N'):
 for place in range(9):
  for w in product('BPHQ',repeat=8):
   if (r:=classify(''.join(w[:place])+t+''.join(w[place:]))) is not None:K[r]+=1
print('Labeled cyclic slot cover:',sorted(K.items()))
assert K=={('N','fan'):1890,('N','same-color-N0-pair'):1602,('O','fan'):1197,('O','two-P0-flanks'):18,('all-B','fan'):463}
