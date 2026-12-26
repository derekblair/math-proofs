from itertools import combinations
from pathlib import Path
C=(1<<64)-1
terms=[0]+[1<<i for i in range(6)]+[(1<<i)|(1<<j) for i,j in combinations(range(6),2)]
ev=[sum(1<<j for j,m in enumerate(terms) if x&m==m) for x in range(64)]
seq=[sum(1<<x for x in range(64) if x&m==m) for m in terms]
def points(x):
 while x:
  b=x&-x;x^=b;yield b.bit_length()-1
def vals(F,V):
 R={}
 for j in points(F):
  s=ev[j];b=(V>>j)&1
  while s:
   i=s.bit_length()-1
   if i not in R:R[i]=(s,b);break
   r,c=R[i];s^=r;b^=c
  if not s and b:return []
 A=[0]
 for j in range(22):
  if j not in R:A += [v|(1<<j) for v in A]
  else:
   mask,b=R[j]
   A=[v|(((mask&v).bit_count()%2^b)<<j) for v in A]
 out=[]
 for a in A:
  s=0
  for j in points(a):s^=seq[j]
  out.append(s)
 return out
def scan(Q,B):
 assert len(B)==7 and sum(b.bit_count() for b in B)==64
 A0,A4,A8=(Q&B[j] for j in [0,2,4])
 S0,S4=(B[j]&~Q for j in [0,2])
 assert [x.bit_count() for x in (A0,A4,A8,S0,S4)]==[27,8,1,8,20]
 G=S0|S4|A8;O=S4|A8
 xor=Q^B[2]
 pairs=solutions=maxn=0
 for k in points(S0|S4):
  E=1<<k;j4=bool(E&S4)
  V=[vals(G,(O&~E)|(b<<k)) for b in range(2)]
  maxn=max(maxn,*(len(x) for x in V))
  for exception in range(3):
   bit=[int((i==exception)==j4) for i in range(3)]
   W=[]
   for i,t in enumerate((192,96,96)):
    R={}
    for p in V[bit[i]]:
     base=20-j4+bit[i]+1+4*8-3*(p&A4).bit_count()+9*(p&A0).bit_count()
     d=t-base
     if d>=0 and d%4==0 and d//4<=7+j4:R[p]=d//4
    W.append(R)
   for p,n in W[0].items():
    for q,m in W[1].items():
     if p&q&A0 or (~p)&(~q)&A4:continue
     r=p^q^xor
     if (v:=W[2].get(r)) is None or n+m+v!=7+j4:continue
     pairs+=1
     if ((p|q|r)&A0)!=A0 or (p&q&r&A4):continue
     solutions+=1
 return solutions,pairs,maxn
Q=[]
for l in Path('/dev/stdin').read_text().splitlines():
 if not l.startswith('masks '):continue
 q,*b=map(int,l.split()[1:]);Q.append((q,b))
assert Q
S=P=M=0
for q,b in Q:
 s,p,m=scan(q,b);S+=s;P+=p;M=max(M,m)
print('masks',len(Q),'solutions',S,'weight-compatible pairs',P,'max parity affine space',M)
