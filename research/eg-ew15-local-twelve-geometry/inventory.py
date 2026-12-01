from itertools import product
from collections import Counter
pairs=((0,1),(0,2),(1,2),(0,3),(1,3),(0,4),(2,4))
target={4,8,16,32}
S=(5,6,7,9,10,11,12)
C={(i%15,i//15) for i in range(30)}
breaks=set()
for z in product(range(2),repeat=15):
 B=sorted(i+15*j for i,j in enumerate(z))
 G=tuple((B[(i+1)%15]-B[i]-1)%30+1 for i in range(15))
 if max(G)>6:continue
 breaks.add(min((W+W)[i:i+15] for W in (G,G[::-1]) for i in range(15)))
g=Counter(map(max,breaks))
m=Counter(G.count(6) for G in breaks)
p=Counter(j for G in breaks for j in G if G.count(6)==0 or (G.count(6)==1 and j==6))
assert g=={2:1,3:33,4:157,5:167,6:120}
assert m=={0:358,1:108,2:11,3:1}
assert p=={1:2300,2:1620,3:810,4:430,5:210,6:108}
raw=Counter(); maybe=Counter()
for w in product(S[1:],S,S,S,S):
 k=w.count(12)
 if not k:continue
 raw[k]+=1
 if all(w[i]+w[j]-2 not in target for i,j in pairs):maybe[k]+=1
assert raw=={1:5616,2:1944,3:336,4:29,5:1}
assert maybe=={1:1829,2:827,3:206,4:24,5:1}
for name,X in [('max-gap',g),('span-six count',m),('one-12 scope span',p),('new raw words',raw),('new words after adjacent face test',maybe)]:
 print(name,sorted(X.items()),'total',sum(X.values()))
def ok(k,S):return not any(k+a in target for a in S)
A=(1,5,11,16);B=(2,4,10,15)
Z=[]
for a,b,c in product(range(3,8),repeat=3):
 if a+b+c-6 in target:continue
 if all(ok(k,X) for k,X in [(a,A),(b,B),(c,A),(b+c-2,A),(a+c-2,B),(a+b-2,A)]):Z.append((a,b,c))
assert Z==[(6,5,6)]
print('cap angles through 7:',Z)
