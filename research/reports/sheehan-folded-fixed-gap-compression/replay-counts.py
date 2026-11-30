from collections import Counter
from itertools import permutations,product
def literal(p):
 n=len(p);z=Counter()
 if n==1:return Counter({(0,0):1})
 # Exhaust edge subset via degree branching (no forced-rung-to-cut lemma).
 E=[(i,i+1)for i in range(n-1)]+[(n+i,n+i+1)for i in range(n-1)]+[(i,n+p[i])for i in range(n)]
 targets=[1 if i%n in [0,n-1] else 2 for i in range(n*2)]
 rem=Counter(u for e in E for u in e); G=[[] for i in targets]
 def rec(j,k):
  if j==len(E):
   v=0;prev=-1;seen={0}
   while True:
    nbr=[u for u in G[v] if u!=prev]
    if not nbr:break
    prev,v=v,nbr[0];seen.add(v)
   if v not in [n-1,2*n-1]:return
   u=n
   while u not in seen:
    seen.add(u)
    nbr=[w for w in G[u] if w not in seen]
    if not nbr:break
    u=nbr[0]
   if len(seen)==2*n:z[(k,int(v==2*n-1))]+=1
   return
  a,b=E[j];rem[a]-=1;rem[b]-=1
  if targets[a]<=rem[a] and targets[b]<=rem[b]:rec(j+1,k)
  if targets[a]>0 and targets[b]>0:
   G[a].append(b);G[b].append(a);targets[a]-=1;targets[b]-=1
   rec(j+1,k+int(j>=2*n-2))
   G[a].pop();G[b].pop();targets[a]+=1;targets[b]+=1
  rem[a]+=1;rem[b]+=1
 rec(0,0);return z
from random import Random
from gap_count import weighted_covers, compress

if __name__=='__main__':
    r=Random(430984)
    trials=shrink=0
    for n in range(2,11):
        for j in range(85):
            p=list(range(n))
            if j%3==0:
                r.shuffle(p)
            elif j%3==1:
                S=[i for i in range(n) if r.getrandbits(1)]
                t=S.copy()
                r.shuffle(t)
                for a,b in zip(S,t):p[a]=b
            else:
                S=list(range(n));r.shuffle(S)
                for a,b in zip(S[::2],S[1::2]):
                    if r.getrandbits(1):p[a],p[b]=b,a
            d=weighted_covers(p)
            assert d==literal(p),(p,d,literal(p))
            q=compress(p)
            assert {z for _,z in d}=={z for _,z in weighted_covers(q)}
            if len(q)<n:shrink+=1
            trials+=1
    for n in range(2,27):
        assert weighted_covers(list(reversed(range(n))))==Counter({(0,0):1,(2,1):n-1})
    print(f'{trials} exact full weighted comparisons ({shrink} strictly compressed); 25 literal reversal formulas')
