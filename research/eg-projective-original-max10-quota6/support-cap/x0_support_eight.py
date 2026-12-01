from itertools import combinations,permutations
from collections import Counter
C=10
e=lambda a,b:tuple(sorted((a,b)))
def rim_candidates(S):
 A={e(x,(x+1)%10) for x in S if (x+1)%10 in S}
 clauses={tuple(sorted((e(v,a),e(v,b)))) for a,b in A for v in S-{a,b}}
 clauses={c for c in clauses if not(set(c)&A)}
 E=set(combinations(sorted(S),2))
 seen=set();valid=set()
 def walk(T,R):
  if len(A)+len(T)>16 or T in seen:return
  seen.add(T)
  if not R:
   U=E-A-T
   for k in range(17-len(A)-len(T)):
    for Q in combinations(sorted(U),k):valid.add(frozenset(A|T|set(Q)))
   return
  c=max(R,key=lambda q:sum(len(set(r)&set(q)) for r in R))
  for a in c:walk(T|{a},tuple(r for r in R if a not in r))
 walk(frozenset(),tuple(sorted(clauses)))
 return A,valid
def cap(S,A,rim):
 E=set(rim)|{e(C,v) for v in S}
 assert all(sum(v in edge for edge in E)>=2 for v in S|{C})
 n=len(S)+1;m=len(E);f=m-n+1
 if f<1 or m not in (23,24):return 0
 T=sorted(S)
 angles={e(a,b) for a,b in zip(T,T[1:]+T[:1])}
 fixed={(a,b,C) for a,b in A}
 order=tuple(sorted(E)); ind={a:i for i,a in enumerate(order)}
 def ev(w):return [e(a,b) for a,b in zip(w,w[1:]+w[:1])]
 masks={w:tuple(ind[a] for a in ev(w)) for w in fixed}
 for k in ((3,4) if m==23 else (3,)):
  for w0 in combinations(sorted(S|{C}),k):
   for seq in permutations(w0[1:]):
    w=(w0[0],)+seq
    if w[1]>w[-1] or w in fixed:continue
    if not set(ev(w))<=E:continue
    if C in w:
     i=w.index(C)
     if e(w[i-1],w[(i+1)%k]) not in angles:continue
    masks[w]=tuple(ind[a] for a in ev(w))
 rims=set(masks)-fixed
 left=[2]*m
 for w in fixed:
  for i in masks[w]:left[i]-=1
 res=0
 def dfs(used,n4):
  nonlocal res
  if not any(left):
   if n4==(m==23) and len(used)+len(fixed)==f:res+=1
   return
  avail=[w for w in rims-used if (len(w)==3 or n4==0) and all(left[i]>0 for i in masks[w])]
  p=min((i for i in range(m) if left[i]),key=lambda i:sum(i in masks[w] for w in avail))
  for w in avail:
   if p not in masks[w]:continue
   for i in masks[w]:left[i]-=1
   dfs(used|{w},n4+(len(w)==4))
   for i in masks[w]:left[i]+=1
 dfs(set(),0)
 return res
for b in range(1,6):
 S=set(range(10))-{0,b}
 A,rows=rim_candidates(S)
 k=Counter(len(r) for r in rows); out=Counter()
 for r in rows:
  n=cap(S,A,r)
  if n:out[len(r)]+=1
 print('missing',b,k,'cap-supported',out,flush=True)
 assert k=={1:{16:1},2:{15:1,16:19},3:{16:2},4:{15:1,16:14},5:{16:2}}[b]
 assert not out
