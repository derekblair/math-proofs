from sys import stdin,stderr
from itertools import takewhile
from peel_spectra import D
def rough(S):
 L=S[-1];gap={L-x for x in S};E=[d for d in gap if d and not d%2];C=Q=0
 for d in gap-{0}:
  t=len(list(takewhile(lambda z:z in gap,(i*d for i in range(1,5)))))
  if d+2 not in D:C+=t*(1+sum(z//2+1<=min(d,L-d-1) and z+4 not in D for z in E))
  k=2
  while k+d<=L and 2*k+d in D:k*=2
  if k+d>L:continue
  w=k+d
  use=sorted(d-z//2 for z in [0,*E] if d-z//2>=max(1,2*w-L));q=0;prev=-3
  for u in use:
   if u>=prev+2:q+=1;prev=u
  Q+=t*min(1+q,1+(L-w)//2)
 return 2*C+5*Q
if __name__=='__main__':
 n=0
 for r in stdin:
  S=tuple(map(int,r.split()))
  if S[-1]+1<=rough(S):n+=1;print(*S)
 print(n,file=stderr)
