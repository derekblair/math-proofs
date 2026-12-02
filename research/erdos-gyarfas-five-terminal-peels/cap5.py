from itertools import combinations,combinations_with_replacement
from functools import cache
from collections import Counter
from peel_spectra import profiles,D

@cache
def matrices(gap,k):
 if k==1:return [()]
 P=list(combinations(range(k-1),2));new=list(combinations(range(k),2));R=[]
 for old in matrices(gap,k-1):
  oldvals=dict(zip(P,old));vals={}
  def go(i):
   if i==k-1:
    R.append(tuple(vals[a] if b==k-1 else oldvals[a,b] for a,b in new));return
   for v in gap:
    if all(vals[j]>=oldvals[j,i]+v+2 and (vals[j]-oldvals[j,i]-v)%2==0 for j in range(i)):
       vals[i]=v;go(i+1)
  go(0)
 return R

def largest(S,degree,limit=1000):
 L=S[-1]; gap={L-x for x in S};d=max(gap)
 choices=[]
 for w in range(d+1,L+1):
  k=w-d
  if k not in {1,2,*D} or 2*w-d in D:continue
  for a in range(L-w+1):
   choices.append((a,a+w,degree[d]-2 if k>=2 else 0))
 if len(choices)>limit:return None
 OK=[0]*len(choices)
 for i,j in combinations(range(len(choices)),2):
  a,b,_=choices[i];c,e,_=choices[j]
  if min(b,e)<=max(a,c) or ((a<=c and e<=b) or (c<=a and b<=e)):continue
  ov=min(b,e)-max(a,c)
  if 2*d-2*ov in gap and 2*(max(b,e)-min(a,c))-2*d not in D:
   OK[i]|=1<<j
 best=0
 def go(I,V,U):
  nonlocal best
  best=max(best,V.bit_count()+U)
  while I:
   b=I&-I;I-=b
   i=b.bit_length()-1;a,z,c=choices[i]
   go(I&OK[i],V|(1<<a)|(1<<z),U+c)
 go((1<<len(choices))-1,0,0)
 return best

def cap(S, improve=False):
 L=max(S);gap=tuple(sorted(L-x for x in S));E=[d for d in gap if d>0 and d%2==0]
 degree={d: max(k for k in range(2,6) if any(d in A for A in matrices(gap,k))) for d in gap[1:]}
 C=Q=0; any_two=False
 X=largest(S,degree) if improve else None
 for d in gap[1:]:
  if X is not None and d==gap[-1]:continue
  t=len(list(__import__('itertools').takewhile(lambda z:z in gap,(j*d for j in range(1,len(gap))))))
  if not d+2 in D:
   C+= t*(1+sum(z//2+1<=min(d,L-d-1) and z+4 not in D for z in E))
  powers=[k for k in {2,*D} if k+d<=L and 2*k+d not in D]
  if not powers:continue
  if degree[d]==2:
   any_two=True;continue
  w=d+min(powers)
  use=sorted(d-z//2 for z in [0,*E] if d-z//2>=max(1,2*w-L))
  keep=[]
  for u in use:
    if not keep or u>=keep[-1]+2:keep.append(u)
  Q+=t*min(1+len(keep),1+(L-w)//2)*degree[d]
 return 2*C+Q+2*any_two+(X or 0)

if __name__=='__main__':
 C=[]
 for T in profiles(5):
  S=tuple(x-5 for x in T);K=cap(S)
  if max(S)+1<=K:C.append(S);print(S,K)
 print(len(C),'remain')
