# independent check of agy Thm R5.2: a^T A^k c <= c_k sqrt(1a * 1c) Delta^{k+1} when a+c+deg<=Delta (case 1)
import random, math
from fractions import Fraction as F
random.seed(52); bad=0; n_checks=0; worst=0.0
for trial in range(1500):
    n=random.randint(2,14); D=random.randint(2,9); k=random.randint(1,6)
    adj=[[0]*n for _ in range(n)]; deg=[0]*n
    edges=[(i,j) for i in range(n) for j in range(i+1,n)]; random.shuffle(edges)
    for i,j in edges:
        if random.random()<0.6 and deg[i]<D and deg[j]<D: adj[i][j]=adj[j][i]=1; deg[i]+=1; deg[j]+=1
    a=[]; c=[]
    for v in range(n):
        room=D-deg[v]; x=random.randint(0,room); y=random.randint(0,room-x); a.append(x); c.append(y)
    if sum(a)==0 or sum(c)==0: continue
    vec=c[:]
    for _ in range(k): vec=[sum(adj[i][j]*vec[j] for j in range(n)) for i in range(n)]
    lhs=sum(ai*vi for ai,vi in zip(a,vec))
    ck=2/(k+2)*(k/(k+2))**(k/2)
    rhs=ck*math.sqrt(sum(a)*sum(c))*D**(k+1)
    n_checks+=1; worst=max(worst,lhs/rhs if rhs else 0)
    if lhs>rhs*(1+1e-12): bad+=1; print("VIOL",n,D,k,lhs,rhs)
print("checks",n_checks,"viol",bad,"max ratio lhs/rhs",round(worst,4))
