from itertools import permutations,product
X=(0,0,1,2,3,3)
ed=((0,1),(1,2),(2,3))
ok={}
for c in range(8):
 for t in (0,1):
  ok[c,t]=[s for s in range(16) if all(not((s>>i&1)==(s>>j&1)==(c>>e&1)) for e,(i,j) in enumerate(ed))]
N=F=0; witness=[]
for Y in sorted(set(permutations(X))):
 for c,d in product(range(8),repeat=2):
  bad=[]
  for t in range(2):
   pairs={sum(1<<k for k,(x,y) in enumerate(zip(X,Y)) if (i>>x&1)==(j>>y&1)==1-t) for i in ok[c,t] for j in ok[d,t]}
   # Ignore larger masks when a subset already occurs.
   if 0 in pairs: bad.append([]); continue
   pairs={p for p in pairs if not any(q!=p and q&p==q for q in pairs)}
   bad.append([m for m in range(64) if all(m&p for p in pairs)])
  N+=1
  if any(not(a&b) for a in bad[0] for b in bad[1]):
    F+=1
    if len(witness)<5: witness.append((Y,c,d,next((a,b) for a in bad[0] for b in bad[1] if not(a&b))))
print(N,F,witness)
