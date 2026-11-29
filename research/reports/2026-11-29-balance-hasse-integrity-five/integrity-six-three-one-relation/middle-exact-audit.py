from pair3 import join
from gen3 import bits
from random import Random
from math import factorial, comb,prod
from subprocess import run
R=Random(372)
F=open('major2');n,m=map(int,next(F).split())
T=[tuple(map(int,next(F).split()[1:])) for _ in range(n)]
def LE(D):
 V=(1<<len(D))-1;dp=[0]*(V+1);dp[0]=1
 for S,v in enumerate(dp):
  if v:
   for x in bits(V^S):
    if not D[x]&~S:dp[S|1<<x]+=v
 return dp[V]
A=[tuple(sorted(R.sample(range(n),R.randint(1,4)))) for _ in range(100)]
S=''.join(str(len(a))+' '+' '.join(map(str,a))+'\n' for a in A)
N=0
for a,l in zip(A,run(['./middle-exact-audit'],input=S,text=True,capture_output=True,check=True).stdout.splitlines(),strict=True):
 D=[0,1,0];base=[]
 for i in a:
  base.append(len(D)-3);D=join(D,T[i])
 e,*counts=l.split();p=prod(factorial(len(T[i])-3) for i in a)
 assert int(e)==p*LE(D)
 for token in counts:
  xy,q=token.split(':');i,j,x,y=map(int,xy.split(','))
  x=x+(base[i] if x>=3 else 0)
  if i==j:y=y+base[i];scale=p
  else:
   k,l=len(T[a[i]])-3,len(T[a[j]])-3
   y=y-k+base[j]
   scale=p*comb(k+l,k)
  O=list(D);O[y]|=1<<x
  assert int(q)==scale*LE(O),(a,x,y)
  N+=1
print('literal ideal DP versus all-chamber factorial factors:',len(A),'denominators,',N,'events')
