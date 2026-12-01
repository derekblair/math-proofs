from pathlib import Path
from collections import Counter
from orderkey import ring,cyc
from itertools import accumulate
W=tuple(tuple(map(int,g)) for g in Path('breaks.txt').read_text().splitlines())
G=W[10];M={0,1,2,9,12,13,14};R=ring(G)
S={(R[i],r) for i,r in enumerate(G) if i not in M}
P={x for a,r in S for x in (a,(a+r)%15)}
O=cyc(tuple(x for x in R if x in P))
F=set();maxes=Counter();cert=[]
for i in range(1<<14):
 b=tuple(sorted(x+15*((i>>x-1)&1) if x else x for x in range(15)))
 v=tuple((b[(j+1)%15]-b[j])%30 for j in range(15))
 literal=S<=set(zip((a%15 for a in b),v))
 bits=tuple(int(a+15 in b) for a in range(15))
 t=bits[3]
 signed=all(bits[x]==t for x in (3,4,6,7,8,9,14)) and all(bits[x]==1-t for x in (5,10,11,12,13))
 assert literal==signed
 if not literal:continue
 assert O==cyc(tuple(a%15 for a in b if a%15 in P))
 J={j for j,(a,r) in enumerate(zip(b,v)) if (a%15,r) not in S}
 D=[]
 for x in range(15):
  for d in (1,-1):
   p=tuple((x+d*j)%15 for j in range(15))
   D.append((tuple(v[j] for j in p),tuple(k for k,j in enumerate(p) if j in J)))
 F.add(min(D));maxes[max(v)]+=1
print('base incidence',sorted(S),'visible order',O,flush=True)
print('literal schedules by max span',dict(sorted(maxes.items())),'canonical marked patterns',len(F),flush=True)
for v,J in sorted(F):
 print(v,J, W.index(v) if v in W else 'outside',flush=True)
from shape_scan import surv
def normalize(v,J):
 return min((tuple(v[(o+d*i)%15] for i in range(15)),tuple(i for i in range(15) if (o+d*i)%15 in J))
            for o in range(15) for d in (1,-1))
assert F=={normalize(W[k],J) for k,J in surv}
assert maxes==Counter({5:7,6:1}) and len(F)==8
print('independent no-span-cap census agrees exactly with signed-bit formula and cross-word marked orbits')
