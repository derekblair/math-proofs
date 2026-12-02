from geom import *
from glue import extend
from itertools import product,combinations
from subprocess import check_output
from ast import literal_eval
def rows(file):
 data=literal_eval(check_output(['python',file],text=True).splitlines()[-1])
 return {(k[0][0],k[0][1],*(m for e,m in k[1])) for K,v in data
         if (k:=literal_eval(K))[-1]=='signature'}
NN=rows('mixed_nonagon_flank.py');NO=rows('mixed_octagon_flank.py')
K=Counter()
K1=Counter();K2=Counter();K3=Counter()
def make(r,ds):
 G=[set() for _ in range(6)];F={i:set() for i in range(3)}; seq={}
 def add(a,b): G[a].add(b);G[b].add(a)
 for i in range(3):add(i,i+3)
 for i in range(3):
  for p,l in enumerate((r[i],ds[i]-2-r[i])):
   arc=[3*p+(i-1)%3,*range(len(G),len(G)+l-1),3*p+i]
   seq[i,p]=arc
   G.extend(set() for _ in range(l-1))
   F[i].update(arc)
   for a,b in zip(arc,arc[1:]):add(a,b)
 return G,F,seq
for r in product(range(1,7),range(1,7),range(1,6)):
 G,F,A=make(r,(9,9,8))
 C=cycles(G)
 for M0 in product(*[[-1]+sorted(F[i]) for i in (0,1)], [x for n in (1,2) for x in combinations(F[2],n)]):
  marksets=[{M0[0]}-{-1},{M0[1]}-{-1},set(M0[2])]
  marked=set.union(*marksets)
  if any(marked&F[i]!=marksets[i] for i in range(3)):continue
  OK=True
  for i in range(3):
   j=(i+1)%3
   a,b=(i,j) if j!=0 else (j,i)
   t=len(marked & {i,i+3})
   la=len(marked & {i+3,A[a,1][-2 if a==i else 1]})
   lb=len(marked & {i+3,A[b,1][-2 if b==i else 1]})
   ha=len(marked & {i,A[a,0][-2 if a==i else 1]})
   hb=len(marked & {i,A[b,0][-2 if b==i else 1]})
   if ((9,len(marksets[a])),((9 if i==0 else 8),len(marksets[b])),t,la,ha,lb,hb) not in (NN if i==0 else NO):
    OK=False;break
  if not OK:continue
  M=sum(1<<u for u in marked);K['base']+=1
  if any(target(d,(b&M).bit_count()) for b,d in C):continue
  K['base_survive']+=1
  def go(G,F,M,_):
   j=1
   if j in F[3]:
    K['unified']+=1;return
   def go2(G,F,M,_):
    j=2
    if any(j in F[c] for c in (3,4)):
     K['unified']+=1;return
    extend(G,F,M,6,4,(2,0),(1,3,4),j,K3,None)
   extend(G,F,M,6,4,(1,2),(0,3),j,K2,go2)
  extend(G,F,M,6,4,(0,1),(2,),0,K1,go)
print(K,K1,K2,K3)
assert K['base']==2330 and K['base_survive']==73 and not K['unified']
assert K1['extension','tested']==92 and K1['extension','survive']==12
assert K2['extension','tested']==24 and not K2['extension','survive']
