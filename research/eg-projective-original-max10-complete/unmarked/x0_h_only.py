from geom import *
from glue_native import extend
P=dict(P=(5,0),Q=(5,1),H=(6,0),U=(6,4),B=(7,0),C=(7,3),J=(8,1),O=(8,2),N=(9,0),M=(9,1),X=(10,0))
def pair(a,b,t):
 d,m=P[a];e,n=P[b];return t<=min(m,n) and 2-t<=min(d-m,e-n) and not target(d+e-2,m+n-t)
def ok(a,b):return any(pair(a,b,t) for t in range(3))
def base(a,b):
 if not(ok('X',a) and ok('X',b) and ok(a,b)):return
 T=(10,P[a][0],P[b][0]); R=[(0,1,2)]*2
 G,F,C=patch(R,{(1,i):d-2 for i,d in enumerate(T)},{0},T)
 A=F[1]-F[0];B=F[2]-F[0]
 CY=cycles(G)
 for H,L in product(combinations(A,P[a][1]),combinations(B,P[b][1])):
  H,L=set(H),set(L);m=H|L
  if m&F[1]!=H or m&F[2]!=L:continue
  if not pair(a,b,len(m&F[1]&F[2])):continue
  M=sum(1<<i for i in m)
  if not any(target(d,(x&M).bit_count()) for x,d in CY):yield G,F,M
import json
E=json.load(open('x0-rim-triples.json'))
W=[]
def run(w):return (w+'H').find('H',1)-1
def word(w):
 if len(w)==10:
  if w[-2:]+w[0] not in E or w[-1]+w[:2] not in E or 'X'*7 in w+w:return
  R=[q[i:]+q[:i] for q in (w,w[::-1]) for i in range(10) if q[i]=='H']
  if w==min(R,key=lambda z:(-run(z),z)):W.append(w)
  return
 for a in 'HBNX':
  if a=='H' and w.count('H')>=3 or a=='X' and w.count('X')>=7:continue
  if len(w)<2 or w[-2:]+a in E:word(w+a)
word('H')
print('WORDS',len(W),flush=True)
trie={}
for w in W:
 S=trie
 for z in w:S=S.setdefault(z,{})
 S['END']=w
stats=defaultdict(Counter); End=Counter()
def depth(G,F,M,last,prev,where,j):
 if 'END' in where:
  if len(F[last]&F[1])==2:End[where['END']]+=1
  return
 v,=(F[0]&F[last])-F[prev]
 if any(v in F[k] for k in F if k not in (0,last)):return
 for z,node in where.items():
  new=len(F)
  extend(G,F,M,*P[z],(0,last),tuple(k for k in F if k not in (0,last)),v,stats[j],
         lambda Q,R,N,E:depth(Q,R,N,new,last,node,j+1))
for l,sub in sorted(trie.items()):
 for a,v in sorted(sub.items()):
  for G,F,M in base(l,a):depth(G,F,M,2,1,v,2)
  print(l,a,dict(stats),sum(End.values()),flush=True)
print('END',dict(stats),sum(End.values()),End,flush=True)
assert len(W)==14898 and not End
assert stats[7]['extension','tested']==79100 and not stats[7]['extension','survive']
