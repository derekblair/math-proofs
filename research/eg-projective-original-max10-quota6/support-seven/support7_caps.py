exec(open('x0_support_eight.py').read().split('def cap')[0].replace('>16','>14').replace('range(17-','range(15-'))
S=set(range(7));A,rows=rim_candidates(S)
k=Counter(len(r) for r in rows);res=Counter()
for r in rows:
 E=set(r)|{e(C,v) for v in S}; m=len(E); f=m-7
 gap=2*m-3*f
 assert 19<=m<=21
 W=list(sorted(S))
 angles={e(a,b) for a,b in zip(W,W[1:]+W[:1])}
 fixed={(a,b,C) for a,b in A};order=tuple(sorted(E));ind={a:i for i,a in enumerate(order)}
 def ev(w):return [e(a,b) for a,b in zip(w,w[1:]+w[:1])]
 opts={w:tuple(ind[a] for a in ev(w)) for w in fixed}
 # All nonbacktracking walks of length <=5 in a simple graph are
 # simple except a triangle plus a length-2 closed walk, which backtracks.
 for q in range(3,gap+4):
  for p in combinations(sorted(S|{C}),q):
   for tail in permutations(p[1:]):
    w=(p[0],*tail)
    if w[1]>w[-1] or w in fixed or not set(ev(w))<=E:continue
    if C in w:
     i=w.index(C)
     if e(w[i-1],w[(i+1)%q]) not in angles:continue
    opts[w]=tuple(ind[a] for a in ev(w))
 left=[2]*m
 for w in fixed:
  for i in opts[w]:left[i]-=1
 poss=set(opts)-fixed
 solutions=set()
 def dfs(occ,g):
  if not any(left):
   if g==gap:solutions.add(tuple(sorted(occ|fixed)))
   return
  cand=[w for w in poss-occ if len(w)-3+g<=gap and all(left[j] for j in opts[w])]
  p=min((i for i in range(m) if left[i]),key=lambda i:sum(i in opts[w] for w in cand))
  for w in cand:
   if p not in opts[w]:continue
   for i in opts[w]:left[i]-=1
   dfs(occ|{w},g+len(w)-3)
   for i in opts[w]:left[i]+=1

 dfs(set(),0)
 if solutions:
  res[len(r)]+=1
  print('CAPS',len(solutions))
  import json
  json.dump([sorted(fixed),sorted(solutions)],open('support7-caps.json','w'),sort_keys=True)
print(k,res)
assert k=={12:1,13:9,14:41} and res=={14:1}
