from itertools import product
from pathlib import Path
from collections import Counter
A='5679XYZ'
S=dict(zip(A,(5,6,7,9,10,11,12)))
E=((0,1),(0,2),(1,2),(0,3),(1,3),(0,4),(2,4))
T={4,8,16,32}
Q=set()
for t in product(A[1:],A,A,A,A):
 if t.count('Z')==1 and all(S[t[i]]+S[t[j]]-2 not in T for i,j in E):Q.add(''.join(t))
assert len(Q)==1829
L=Path('REPLAY.log').read_text().splitlines()
D={l.split()[0]:tuple(map(int,l.split()[1:])) for l in L}
assert len(L)==len(D)==len(Q) and D.keys()==Q
tot=Counter(); per=[Counter() for _ in range(5)]; modes=Counter()
for w,(a,b,c,m) in D.items():
 assert 0<=c<=b<=a and 0<=m<16 and bool(c)==bool(m)
 v=w[0]+w[2]+w[1]+w[4]+w[3]
 rev=(m&9)|((m&2)<<1)|((m&4)>>1)
 assert D[v]==(a,b,c,rev)
 stats={'rows':1,'proper':a,'dyadic_free':b,'rim_compatible':c,'nonzero':int(bool(c))}
 tot.update(stats);per[w.index('Z')].update(stats)
 modes[m]+=1
for l in Path('SPAN6.log').read_text().splitlines():
 w,a,b,c,m=l.split();a,b,c,m=map(int,(a,b,c,m))
 x,y,z,r=D[w]
 assert (a,b)==(x,y) and 0<c<=z and (m&r)==m and m>0
print('total',dict(tot))
for i,c in enumerate(per):print('12 in slot',i,dict(c))
print('mode histogram',sorted(modes.items()))
print('reverse checks',len(D),'span-six witnesses',len(Path('SPAN6.log').read_text().splitlines()))
