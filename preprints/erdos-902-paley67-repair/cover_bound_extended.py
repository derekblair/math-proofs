import itertools,json
p=67
Q={i*i%p for i in range(1,p)}
O=[{(v+x)%p for x in Q} for v in range(p)]
r=66
A=O[r]
B=set(range(p))-{r}-A
# Unique common dominator r implies the 4-set lies wholly in O[r].
assert len(A)==len(B)==33
def bad(q):
 return not any(all(x in O[v] for x in q) for v in range(p) if v!=r and v not in q)
holes=[q for q in itertools.combinations(sorted(A),4) if bad(q)]
assert len(holes)==330
hole_set={tuple(q) for q in holes}
# A multiplier in Q centered at r fixes the seed deletion and preserves all arcs.
for s in Q:
 f=lambda y:(r+s*(y-r))%p
 assert {f(v) for v in A}==A
 assert {f(v) for v in B}==B
 assert {tuple(sorted(map(f,q))) for q in holes}==hole_set
for W in (A,B):
 v=min(W)
 assert {(r+s*(v-r))%p for s in Q}==W
def best(v):
 L=sorted(A-O[v]-{v})
 ix={x:i for i,x in enumerate(L)}
 a=[0]*(1<<len(L))
 for q in holes:
  if v in q:continue
  mask=sum(1<<ix[x] for x in q if x not in O[v])
  assert mask
  a[mask]+=1
 for i in range(len(L)):
  step=1<<i
  for ini in range(0,len(a),2*step):
   for j in range(ini+step,ini+2*step):a[j]+=a[j-step]
 vals=[0]*(len(L)+1);arg=[0]*len(vals)
 for m,v in enumerate(a):
  k=m.bit_count()
  if v>vals[k]:vals[k]=v;arg[k]=m
 return L,vals,arg
out=[]
for W in (A,B):
 v=min(W)
 L,vals,arg=best(v)
 # Zero maxima can use a dummy arg=0, but all positive optima use exact cardinality.
 for k,val in enumerate(vals):
  S={x for i,x in enumerate(L) if arg[k]>>i&1}
  assert len(S)==k or val==0
  assert val==sum(v not in q and set(q)<=O[v]|S for q in holes)
 out.append(vals)
lim=200
dp=[0]+[-1]*lim
for vals in out:
 for _ in range(33):
  other=[-1]*(lim+1)
  for c,x in enumerate(dp):
   if x<0:continue
   for t,b in enumerate(vals):
    if c+t<=lim:other[c+t]=max(other[c+t],x+b)
  dp=other
radius=next(i for i,v in enumerate(dp) if v>=len(holes))
print(json.dumps({"holes":len(holes),"two_center_profiles":out,"first_budget_not_ruled_out":radius,"upper_coverage_at_smaller_budgets":dp[:radius]}))

# Limit all centers to at most sixteen new arcs into A. All configurations
# with total radius <= 19 in this truncated model miss an original hole.
dp=[0]+[-1]*19
for a in [out[0]]*33+[out[1]]*33:
 z=[-1]*20
 for i,v in enumerate(dp):
  if v<0:continue
  for c,b in enumerate(a[:17]):
   if i+c<20:z[i+c]=max(z[i+c],v+b)
 dp=z
assert max(dp)<330 and len(best(min(B))[0])==17 and len(best(min(A))[0])==16
print(json.dumps({"truncated_budget_upper_coverage_0_to_19":dp,"forced_center":min(B),"required_targets":best(min(B))[0]}))
def trunc(max_t,budget):
 D=[0]+[-1]*budget
 for t,a in enumerate([out[0]]*33+[out[1]]*33):
  T=[-1]*(budget+1)
  for i,v in enumerate(D):
   if v<0:continue
   for g,b in enumerate(a[:max_t+1]):
    c=g
    if i+c<=budget:T[i+c]=max(T[i+c],v+b)
  D=T
 return D
D=trunc(15,20)
assert max(D)<330
print(json.dumps({"budget_20_with_fifteen_gains_per_center":D}))
