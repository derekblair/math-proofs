from itertools import combinations,product
D={1<<i for i in range(2,12)}
def bounds(S):
 L=max(S);de=[L-x for x in S if x<L]; e=sum(d%2==0 for d in de)
 ap=len(set(b-a for a,b in zip(S,S[1:])))==1
 p=4 if ap else 3
 return e<=3 and L+1<=p*4*(2*(e+1)+5*(e+2))
def profiles(k):
 req=set(range(-1,k+1)); good=set()
 choices={r:[x+r for x in D if k+2<=x+r<=527 and x+r+2 not in D] for r in req}
 def go(A,rs):
  if len(A)>5:return
  if not rs:
   for B in combinations((x for x in range(k+2,528) if x+2 not in D and x not in A),5-len(A)):
    S=tuple(sorted(A|set(B)))
    if not bounds(S):continue
    sums={u+v for u,v in combinations(S,2)}
    if all(any(t+1-2*j in D for t in sums) for j in range(k+1)):good.add(S)
   return
  n=min(rs,key=lambda r:len(choices[r]))
  for x in choices[n]:
   go(A|{x},rs-{r for r in rs if x-r in D})
 for B in combinations(range(max(7,k+2),k+5),max(0,k-3)): # need at least k-3 repeats, k=4,5,6
  A=set(B);go(A,{r for r in req if not any(x-r in D for x in A)})
 return sorted(good)
if __name__=='__main__':
 for k in (5,6):
  C=profiles(k);print(k,len(C));print(C[:300])
