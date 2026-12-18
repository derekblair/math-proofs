from pathlib import Path
from functools import cache
from itertools import groupby
import sys
from collections import defaultdict
from math import comb
import json,sys

def add(B,k,w):
 B[k]=B.get(k,0)+w

def euler(a,m):
 E=[1]
 for j in range(1,m+1):
  s=sum(sum(d*a[d] for d in range(1,k+1) if k%d==0)*E[j-k] for k in range(1,j+1))
  assert s%j==0
  E.append(s//j)
 return E[m]
r=[0,1]
for b in range(2,17):r.append(euler([2*x for x in r],b-1))
S=3
q={1:{(1,0,0,1,0):1}} # leaf mass, root valence cap2, inleaf count cap3, root source, large descendant source
def forests(M,neg,cut):
 D={(0,0,0,0,0):1}
 for b in range(1,M+1):
  # Group buckets by their genuine attachment-adjusted invariants before multiset expansion.
  T={}
  for (l,d,I,source,X),v in q[b].items():
   add(T,(l,min(5,I+(neg and b==1)),max(X, min(5,b-I-int(b==1)) if neg and source else 0)),v)
  for (l,I,X),v in T.items():
   E=D.copy()
   for (a,l0,d0,I0,X0),w in D.items():
    for k in range(1,(M-a)//b+1):
     z=(a+k*b,l0+k*l,min(2,d0+k),min(5,I0+k*I),max(X0,X))
     add(E,z,w*comb(v+k-1,k))
   D=E
 R=[[] for _ in range(M+1)]
 for (a,l,d,I,X),v in D.items():R[a].append((l,d,I,X,v))
 return R

def build(cut):
 global q
 q={1:{(1,0,0,1,0):1}}
 for b in range(2,16):
  L,R=forests(b-1,1,cut),forests(b-1,0,cut)
  B={}
  for a in range(b):
   for l,d,I,S,v in L[a]:
    for ll,dd,II,SS,w in R[b-1-a]:
     add(B,(l+ll,min(2,d+dd),min(5,I+II),int(a==0),max(S,SS)),v*w)
  q[b]=B
  assert sum(B.values())==r[b]
  print('rooted types',cut,b,len(B),r[b],file=sys.stderr)
 return forests(15,1,cut)

def cap(b,l):
 if l==2:return b+int(b in (3,5,7))
 if l==3 and b>=5:return b+1
 return min(31 if b==16 else 2*b-2,3*(b+l)//2-2)


def queue_forest(M,target,low15=False):
 T={}
 for b in range(1,M+1):
  for (l,d,I,source,X),v in q[b].items():
   actual=l+(d==1)
   if b<=2:C=b
   else:
    C=min(cap(b,actual),3*(b+actual)//2-3)
    if b==11 and actual<=6:C=min(C,19)
    if b==12 and actual<=5:C=min(C,20)
    if b==13 and actual<=4:C=min(C,22)
    if low15 and b==15 and actual<=5:C=min(C,26)
   s=C-b
   k=(b,l,s,min(5,I+(b==1)),max(X,min(5,b-I-int(b==1)) if source else 0))
   add(T,k,v)
 D={(0,0,0,0,0):1}
 for (b,l,s,I,X),v in sorted(T.items(),key=lambda x:-x[0][2]):
  E=D.copy()
  for (a,l0,d0,I0,X0),w in D.items():
   for k in range(1,(M-a)//b+1):
    B=a+k*b
    if B+s>target:break
    add(E,(B,l0+k*l,min(2,d0+k),min(5,I0+k*I),max(X0,X)),w*comb(v+k-1,k))
  D=E
 return [(l,d,I,X,v) for (a,l,d,I,X),v in D.items() if a==M]

def loadrows(fn):
 return [json.loads(x) for x in open(fn)]
def shape(X):
 b,l,s,P=X
 C=sorted(map(shape,P))
 return b,l,s,tuple(C)
def mul(A,B):
 R={}
 for (i,s),v in A.items():
  for (j,t),w in B.items():
   add(R,(min(5,i+j),max(s,t)),v*w)
 return R
def multiset(A,k):
 R={(0,0,0):1}
 for (i,s),n in A.items():
  E=R.copy()
  for (q,x,y),w in R.items():
   for j in range(1,k-q+1):
    add(E,(q+j,min(5,x+j*i),max(y,s)),w*comb(n+j-1,j))
  R=E
 return {(x,y):w for (q,x,y),w in R.items() if q==k}
rows=loadrows('GROUPS-H7.ndjson')
if len(sys.argv)>1:
 rows=sorted(rows,key=lambda d:-int(d['w']))
 lookup={}
 for f in sys.argv[1:]:
  for a in loadrows(f):
   if 'index' not in a:continue
   i=a['index']; assert i not in lookup
   assert {k:a[k] for k in ('sh','p','w')}==rows[i]
   lookup[i]=a['result']
 assert set(lookup)==set(range(len(rows)))
else:lookup={i:'open' for i in range(len(rows))}
out=[]
Q17={x["index"] for x in loadrows("QUEUE-FULL17.log") if "index" in x}
NEG=build(0)
for shp,b,threshold,qt0,qt1 in [('1+15',15,1,23,22),('16',16,3,25,24)]:
 Q=[queue_forest(b-1,qt0),queue_forest(b-2,qt1)]
 Q26=queue_forest(15,26,True) if b==16 else []
 @cache
 def weights(node, maxleaf=None):
  n,l,s,P=node
  if n==1:
   assert l==1 and s==0 and not P
   return {(0,0):1}
  mass=n-1-sum(ch[0] for ch in P)
  ell=l-sum(ch[1] for ch in P)
  assert 0<=ell<=mass
  A={}
  for l0,d,I,S,v in NEG[mass]:
   actual=l+(d+len(P)==1)
   if l0==ell and cap(n,actual)-n==s and (maxleaf is None or actual<=maxleaf):
    add(A,(I,S),v)
  if maxleaf is None:assert A
  for C,T in groupby(P):
   k=sum(1 for _ in T)
   A=mul(A,multiset(weights(C),k))
  return A
 for i,row in enumerate(rows):
  if row['sh']!=shp or lookup[i]!='open':continue
  B=[v for v in row['p'] if v[0]==b]
  assert len(B)==1
  N=shape(B[0]); A=weights(N)
  total=sum(A.values()); accepted=sum(w for (I,S),w in A.items() if I>=threshold and (b==16 or I+S>=5))
  assert total==int(row['w']),(row,total)
  onlyqueue=0
  overlap=0
  npos=len(N[-1]); case=npos if npos==0 or N[-1]==((1,1,0,()),) else -1
  needout=3 if b==16 or case==1 else 2
  if case>=0:
   _,l,s,_=N
   for l0,d,I,S,w in Q[case]:
    if l0+case!=l or cap(b,l+(d+case==1))-b!=s:continue
    if I>=threshold and (b==16 or I+S>=5):continue
    onlyqueue+=w
    if l-I>=needout:overlap+=w
  assert accepted+onlyqueue<=total
  gain=0
  if i not in Q17 and case>=0:
   ell=N[1]
   extra=sum(v for (I,S),v in A.items() if not (I>=threshold and (b==16 or I+S>=5)) and ell-I>=needout)
   assert extra>=overlap
   gain=extra-overlap
   assert gain+accepted+onlyqueue<=total
   if (b==16 and ell>=5) or (b==15 and ell>=4+needout):assert gain+accepted+onlyqueue==total
  longgain=0
  P=N[-1]
  if i not in Q17 and len(P)==1 and P[0][0]==b-1 and not P[0][-1]:
   assert case<0
   longgain=sum(v for (I,S),v in A.items() if not (I>=threshold and (b==16 or I+S>=5)) and N[1]-I>=3)
  original4=0
  if b==16 and i not in Q17 and N[1]<=4:
   islong=len(P)==1 and P[0][0]==b-1 and not P[0][-1]
   subtractsign=lambda I: I>=3 or ((islong or case>=0) and N[1]-I>=3)
   exact=weights(N,4)
   original4=sum(v for (I,S),v in exact.items() if not subtractsign(I))
   if case>=0:
    l=N[1]; s=N[2]
    for l0,d,I,S,w in Q[case]:
     actual=l+(d+case==1)
     if l0+case==l and actual<=4 and cap(b,actual)-b==s and not subtractsign(I):
      original4-=w
   assert 0<=original4 and original4+accepted+onlyqueue+gain+longgain<=total
  weak2=0
  if b==16 and i not in Q17 and case==0:
   l,s=N[1:3]
   def applicable(R):
    z=0
    for l0,d,I,S,w in R:
     L=l+int(d==1)
     if l0==l and L>4 and cap(b,L)-b==s and I<3 and l-I==2:
      z+=w
    return z
   weak2=applicable(Q26)-applicable(Q[0])
   assert 0<=weak2<=total-accepted-onlyqueue-gain-longgain-original4
  chain=1; X=N
  while len(X[-1])==1 and X[-1][0][0]==X[0]-1:
   chain+=1;X=X[-1][0]
  terminal=chain if not X[-1] else 0
  chain34=0
  if b==16 and i not in Q17 and terminal in range(2,12):
   assert case<0 and (terminal==2 or longgain==0) and weak2==0
   legal=lambda I:I<3 and (N[1]-I==2 if terminal==2 else N[1]-I>=2)
   chain34=sum(v for (I,S),v in A.items() if legal(I))
   if N[1]<=4:chain34-=sum(v for (I,S),v in weights(N,4).items() if legal(I))
   assert 0<=chain34<=total-accepted-onlyqueue-gain-longgain-original4-weak2
  fork2=0
  head2=None
  one=(1,1,0,())
  if b==16 and i not in Q17:
   if N[-1]==(one,)*2:head2="fork"
   if len(N[-1])==1 and N[-1][0][0]==2:
    head2="b2+" if N[-1][0][-1]==(one,) else "b2-"
    assert N[-1][0][-1] in ((),(one,))
   if len(N[-1])==1 and N[-1][0][0]==15 and N[-1][0][-1]==(one,):head2="terminal-outleaf"
   if len(N[-1])==1 and N[-1][0][0]==14 and not N[-1][0][-1]:head2="r14-leaf-in"
   if len(N[-1])==2 and any(c[0]==14 and not c[-1] for c in N[-1]) and one in N[-1]:head2="r14-leaf-out"
   def fork13(F):
    return len(F)==2 and one in F and any(c[0]==13 and not c[-1] for c in F)
   if len(N[-1])==3 and N[-1].count(one)==2 and any(c[0]==13 and not c[-1] for c in N[-1]):head2="r13-q-two-out"
   if len(N[-1])==1 and N[-1][0][0]==15 and fork13(N[-1][0][-1]):head2="r13-q-unary"
   if head2:
    assert chain34==0 and case<0 and weak2==0 and longgain==0
    fork2=total-accepted-original4
    assert fork2==sum(w for (I,S),w in A.items() if I<3)-sum(w for (I,S),w in weights(N,4).items() if I<3)
  out.append(dict(head2=head2,fork2=fork2,index=i,shape=shp,hiddenRoot=not bool(N[-1]),weight=total,accepted=accepted,queue=onlyqueue,case=case,extra=gain,leaves=N[1],longgain=longgain,original4=original4,weak2=weak2,terminal=terminal,chain34=chain34))
for a in sorted(out,key=lambda a:a['index']):print(json.dumps(a,sort_keys=True))
sums={}
for sh in ('1+15','16'):
 for hint in (False,True):
  A=[a for a in out if a['shape']==sh and hint==a['hiddenRoot']]
  sums[sh+(' hidden' if hint else ' visible')]=[len(A),sum(a['weight'] for a in A),sum(a['accepted'] for a in A)]
print(json.dumps(dict(type='summary',basis='afterH8' if len(sys.argv)>1 else 'afterH7',rows=len(out),
                     full=sum(a['weight'] for a in out),accepted=sum(a['accepted']+a['queue'] for a in out),queue=sum(a['queue'] for a in out),extra=sum(a['extra'] for a in out),gainOriginal4=sum(a['original4'] for a in out),gainWeak2=sum(a['weak2'] for a in out),gainHeads={q:sum(a['fork2'] for a in out if a['head2']==q) for q in ('fork','b2+','b2-','terminal-outleaf','r14-leaf-in','r14-leaf-out','r13-q-two-out','r13-q-unary')},gainChain2To11={k:sum(a['chain34'] for a in out if a['terminal']==k) for k in range(2,12)},longgain={sh:sum(a['longgain'] for a in out if a['shape']==sh) for sh in ('1+15','16')}, extraByType={f'{sh}:{x}':sum(a['extra'] for a in out if a['case']==x and a['shape']==sh) for x in (0,1) for sh in ('1+15','16')},qBreak={f'{shp}:{k}':sum(a['queue'] for a in out if a['shape']==shp and a['case']==k) for shp in ('1+15','16') for k in (0,1)},perShape=sums),sort_keys=True))
