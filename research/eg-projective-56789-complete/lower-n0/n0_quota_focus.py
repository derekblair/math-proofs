from geom import *
from glue_quick import extend
from collections import Counter,defaultdict
from itertools import product,combinations
from sys import argv
D={'P':(5,0),'Q':(5,1),'H':(6,0),'B':(7,0),'C':(7,3),'D':(7,4),'O':(8,2),'T':(8,3),'1':(9,1),'2':(9,2),'3':(9,3)}
S='PQH'
G0='BCDOT123'
ok={}
for a,b in product(D,repeat=2):
 d,m=D[a];e,n=D[b]
 ok[a,b]=any(not target(d+e-2,m+n-t) for t in range(min(2,m,n)+1) if 2-t<=min(d-m,e-n))
 # These adjacent lower-slot pairs are forbidden by their actual triangle at N0.
 if a+b in {'HQ','QH','BQ','QB','BH','HB'}:ok[a,b]=False
q=int(argv[1]); part=int(argv[2]); nshards=int(argv[3]); words=set()
for slots in combinations(range(1,9),q): # 0 is a lower slot
 A=set(slots)
 if 1 not in A or any((i-1)%9 not in A and (i+1)%9 not in A for i in A):continue
 alph=[S if i not in A else ('BO' if any((i+j)%9 not in A for j in (-1,1)) else G0) for i in range(9)]
 def words_go(w):
  j=len(w)
  if j==9:
   if not ok[w[-1],w[0]]:return
   for i,a in enumerate(w):
    if a in S and w[(i-1)%9] in G0 and w[(i+1)%9] in G0:
     if ''.join(w[(i+j)%9] for j in range(-2,3)) not in {'BBPBB','BBPB3','3BPBB'}:return
   lowqh={i for i,x in enumerate(w) if x in 'QH'}
   if any(len(lowqh|{(i-1)%9,(i+1)%9})>4 for i,x in enumerate(w) if x=='P'):return
   rots=[]
   for t in (w,w[::-1]):
    rots.extend(t[i:]+t[:i] for i in range(9) if t[i] in S and t[(i+1)%9] in G0)
   if min(rots)==w:words.add(w)
   return
  for a in alph[j]:
   if not w or ok[w[-1],a]:words_go(w+a)
 words_go('')
print('CANDIDATE-WORDS',q,len(words),flush=True)
trie={}
for i,w in enumerate(sorted(words)):
 if i%nshards!=part:continue
 g=trie
 for a in w:g=g.setdefault(a,{})
 g['END']=w
counts=defaultdict(Counter); terminal=Counter()
def walk(G,F,M,last,prev,z,types):
 if 'END' in z:
  if len(F[last]&F[2])==2:
   terminal[z['END']]+=1
  return
 p,=(F[0]&F[last])-F[prev]
 if any(p in R for j,R in F.items() if j not in (0,last)):return
 for x,sub in z.items():
  def step(G,F,M,E):
   j=len(F)-1
   for k,y in enumerate(types):
    if (x=='P' and y in 'QH') or (y=='P' and x in 'QH'):
     if len(F[j]&F[k])!=2:return
   walk(G,F,M,j,last,sub,types+x)
  extend(G,F,M,*D[x],(0,last),tuple(j for j in F if j not in (0,last)),p,counts[len(types)],step)
for l,tree in trie.items():
 for a,z in tree.items():
  ts=(9,D[a][0],D[l][0]); R=[(0,1,2),(0,1,2)]
  G,F,C=patch(R,{(1,i):d-2 for i,d in enumerate(ts)},{0},ts)
  force=(F[1]&F[2])-F[0] if l=='Q' else set()
  for extra in combinations(F[1]-(F[0]|F[2]),D[a][1]-len(force)):
   M=sum(1<<v for v in set(extra)|force)
   if any(target(d,(b&M).bit_count()) for b,d in cycles(G)):continue
   walk(G,F,M,1,2,z,'-'+a+l)
  print('INITIAL',l+a,list(counts.items()),sum(terminal.values()),flush=True)
print('LOW-N0-QUOTA-END',q,part,nshards,len(words),sum(terminal.values()),sorted(terminal.items()),flush=True)
