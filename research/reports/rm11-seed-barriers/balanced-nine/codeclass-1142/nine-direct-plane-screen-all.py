from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
from sys import argv
p=Path(argv[1])
def rank(V):
 B={}
 for x in V:
  while x:
   k=x.bit_length()-1
   if k not in B:B[k]=x;break
   x^=B[k]
 return len(B)
def cover(S):
 R=set(S)
 lines=[(a,b,a^b) for a,b in combinations(sorted(S),2) if a^b in R and b<a^b]
 deg=Counter(x for l in lines for x in l)
 return len(lines)>=len(S)-8 and max(deg.values(),default=0)<=1,len(lines),max(deg.values(),default=0)
N=Counter(); candidates=[]
for l in p.read_text().splitlines():
 if not l.startswith('code '):continue
 lhs,rhs=l.split(' | ')
 _,id,*puntos=lhs.split()
 n9=int(rhs.split(',')[-1])
 P=[int(x) for x in puntos]
 S=[d for d in range(1,256) if sum((d&x).bit_count()%2 for x in P)==18]
 assert len(S)==n9
 r=rank(S)
 if r<8:
  print('exception rank',r,'c9',n9,'code',id,S)
  candidates.append((int(id),r,S));continue
 if n9>12:continue
 fits,j,k=cover(S)
 N[(n9,fits)]+=1
 if fits:
  print('plane candidate',id,'c9',n9,'lines',j,'maximum degree',k)
  candidates.append((int(id),r,S))
print('full-rank size10–12',sorted(N.items()),'exception candidates',len(candidates))
P=tuple(v<<i for i in (0,2,4,6) for v in (1,2,3))
for n in (10,11,12):
 for S in combinations(P,n):assert cover(S)[0]
print('79 independent-four-plane subset controls')
Path('nine-small-c9-candidates-1152.txt').write_text(''.join(f"{i} {r} {' '.join(map(str,V))}\n" for i,r,V in candidates))
