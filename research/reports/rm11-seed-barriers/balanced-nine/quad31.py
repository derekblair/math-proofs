from collections import Counter
S=[0,1,2,4,8,16,32,64,124,115,86,57]
def sign(x):return 1-2*(x.bit_count()&1)
U=[sum(sign(x&y) for x in S) for y in range(128)]
def quad(y):
 bits=[(y>>i)&1 for i in range(7)]
 b=bits+[bits[i]*bits[j] for i in range(7) for j in range(i+1,7)]
 return sum(x<<i for i,x in enumerate(b))
R=[(quad(y),1) for y in range(1,128) if abs(U[y])==6]
piv={}
for row,rhs in R:
 while row and row.bit_length()-1 in piv:
  a,b=piv[row.bit_length()-1];row^=a;rhs^=b
 if not row:assert rhs==0
 else:piv[row.bit_length()-1]=row,rhs
free=[j for j in range(28) if j not in piv]
M=[quad(y) for y in range(128)]
def candidates():
 for f in range(1<<len(free)):
  q=sum(((f>>i)&1)<<j for i,j in enumerate(free))
  for j,(a,b) in sorted(piv.items()):
   q|=((a&q).bit_count()%2^b)<<j
  yield q
if __name__=='__main__':
 print('piv free',len(piv),len(free))
 C=Counter();R=Counter()
 for q in candidates():
  V=[19]; z=[0,0]; neg=0
  for u,m in zip(U[1:],M[1:]):
   b=(m&q).bit_count()&1;base=-1 if b else 3; V.append(base)
   if b and not u:z[0]+=1
   if not b and abs(u)<=2:z[1]+=1
  E=128*19-sum(x*x for x in V)
  # V=-1→7 changes energy by48 and V=3→-5 by16.
  C['total']+=1
  if E<0 or E%16: continue
  for t in range(z[0]+1):
   s=E//16-3*t
   if 0<=s<=z[1]:R[t,s]+=1
  if any(0<=E//16-3*t<=z[1] for t in range(z[0]+1)):C['energy']+=1
 print(C)
 print('weighted count',sum(R.values()),R)
 for q in candidates():
  V=[19]+[-1 if (m&q).bit_count()&1 else 3 for m in M[1:]]
  z0=[i for i in range(1,128) if V[i]==-1 and U[i]==0]
  z1=[i for i in range(1,128) if V[i]==3 and abs(U[i])<=2]
  E=128*19-sum(x*x for x in V)
  opts=[(t,E//16-3*t) for t in range(len(z0)+1) if E>=0 and E%16==0 and 0<=E//16-3*t<=len(z1)]
  if opts:print(hex(q),len(z0),len(z1),opts)
