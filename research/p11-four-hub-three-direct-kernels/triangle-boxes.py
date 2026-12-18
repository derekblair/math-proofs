from itertools import combinations
from functools import lru_cache
D=100000
BASE=100000
@lru_cache(maxsize=None)
def W(shape):
    a,b,c=shape
    if a*(b+c)<=b*c:return b+c
    s=a*b+a*c+b*c
    assert a*b*c>0
    return (s*s+4*a*b*c-1)//(4*a*b*c)

def cost(p,lower,upper):
    S=[BASE-d for d in lower]
    S[0]=min(S[0],p);S[1]=min(S[1],p)
    S[2]=min(S[2],2*p);S[4]=min(S[4],2*p)
    if BASE+min(S)<=CUTOFF:return True
    es=[min(BASE,2*p),min(BASE,2*p),BASE,BASE,min(BASE,2*p)]
    P={(i,1):es[i] for i in range(5)}
    for l in range(2,5):
      for i in range(5):
        j=(i+l)%5
        ans=min(P[i,l-1]+min(es[(j-1)%5],upper[(j-1)%5]),
                P[(i+1)%5,l-1]+min(es[i],upper[(i+1)%5]))
        for s in range(1,l):
          k=(i+s)%5
          sub=max(P[i,s],P[k,l-s])
          if sub<ans:
            ans=min(ans,max(sub,W(tuple(sorted([S[i],S[k],S[j]])))))
        P[i,l]=ans
    return any(max(P[i,j-i],P[j,5-j+i])<=CUTOFF for i,j in combinations(range(5),2))

for lo,hi in [(x,x+200) for x in range(5000,61000,200)]:
 CUTOFF=lo+99000
 Q=[((0,)*5,(hi,hi,BASE,40000,BASE))];count=0;accepted=0
 while Q:
   a,b=Q.pop();count+=1
   if cost(hi,a,b):accepted+=1;continue
   v=max(range(5),key=lambda j:(b[j]-a[j],j))
   t=(a[v]+b[v])//2
   if not a[v]<t<b[v]:raise RuntimeError((lo,hi,CUTOFF,a,b))
   x=list(a);y=list(b);x[v]=t;y[v]=t
   Q.extend(((a,tuple(y)),(tuple(x),b)))
 print((lo,hi),CUTOFF,count,accepted,flush=True)
assert BASE*27 < 17*(61000+99000)
print('all closed boxes and generic tail certified')
