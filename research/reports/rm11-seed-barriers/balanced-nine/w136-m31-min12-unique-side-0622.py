from collections import Counter
S=[0,1,2,4,8,16,32,64,124,115,86,57]
columns=[1,2,3,4,5,6,8,9,10,13,14,15]
pa=lambda x:x.bit_count()&1
missing=sorted(set(range(1,16))-set(columns))
assert missing[0]^missing[1]^missing[2]==0
def relation(a):
 return sum(pa(a&v)<<j for j,v in enumerate(columns))
for a in range(16):
 r=relation(a);assert not(r.bit_count()&1)
 x=0
 for j,v in enumerate(S):
  if r>>j&1:x^=v
 assert x==0
assert len(set(relation(a)for a in range(16)))==16
U=[sum(1-2*pa(y&x)for x in S)for y in range(128)]
assert U[0]==12 and max(map(abs,U[1:]))==6
C=Counter(abs(v)for v in U[1:])
assert C=={0:24,2:48,4:39,6:16}
print('terminal line-punctured simplex',missing,'Walsh absolute',sorted(C.items()))
