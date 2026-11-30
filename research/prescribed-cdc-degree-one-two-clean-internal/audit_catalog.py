from itertools import product
# Build profiles by *prepending*, then combine the special fork by literal cuts and XOR sets.
D=(1,2,3); B=(0,1)
E=((1,0,0,0,1,0,0,0,1),(0,1,1,0))
S={E:''};todo=[E]
for (R,C) in todo:
 for k in B:
  T=[];W=[]
  for x,y in product(D,repeat=2):
   bits={p^(((x^z)>>1)*k) for z in D if z!=x for p in B if R[3*(z-1)+y-1]>>p&1}
   T.append(sum(1<<p for p in bits))
  for x,y in product(B,repeat=2):
   W.append(min([3]+[int(x!=z)+int(k!=z)+C[2*z+y] for z in B]))
  u=tuple(T),tuple(W)
  if u not in S:S[u]=str(k)+S[(R,C)];todo.append(u)
def literal(w,special=-1):
 cols=[set() for _ in range(9)]
 for v in product(D,repeat=len(w)+1):
  if any(x==y for x,y in zip(v,v[1:])):continue
  if special>=0 and (v[special]^v[special+1])!=1:continue
  z=0
  for p,k in enumerate(w):
   if k=='1' and p!=special:z^=(v[p]^v[p+1])>>1
  cols[(v[0]-1)*3+v[-1]-1].add(z)
 rr=tuple(sum(1<<p for p in s) for s in cols)
 cc=[]
 for pin in B if special>=0 else (-1,):
  for a,b in product(B,repeat=2):
   best=3
   for x in product(B,repeat=len(w)):
    h=(a,*x,b)
    n=sum(q!=r for q,r in zip(h,h[1:]))
    n+=sum(pin!=q if i==special else int(w[i])!=q for i,q in enumerate(x))
    best=min(n,best)
   cc.append(best)
 return rr,tuple(cc)
def pareto(X):
 Y=[]
 for s in sorted(set(X),key=lambda x:(sum(v.bit_count() for v in x[0]),-sum(x[1]),x)):
  if not any(all(p|(q)==q for p,q in zip(t[0],s[0])) and all(a>=b for a,b in zip(t[1],s[1])) for t in Y):Y.append(s)
 return sorted(Y)
if __name__=='__main__':
 base=[[],[],[]]; tagged=[[],[],[]]
 for s,w in S.items():
  assert s==literal(w)
  base[min(len(w),2)].append(s)
 for a,b in product(S.values(),repeat=2):
  # Compute each half with separate literal transitions; join on the two complementary hues at stem 1.
  L,LC=literal(a); R,RC=literal(b)
  q=tuple(sum(1<<p for p in {i^j for l,r in ((2,3),(3,2)) for i,j in product(B,repeat=2) if L[(x-1)*3+l-1]>>i&1 and R[(r-1)*3+y-1]>>j&1}) for x,y in product(D,repeat=2))
  c=tuple(min([3]+[LC[2*x+k]+RC[2*k+y]+int(k!=pin) for k in B]) for pin,x,y in product(B,repeat=3))
  tagged[1+bool(a or b)].append((q,c))
 import json
 print(json.dumps([list(map(pareto,base)),list(map(pareto,tagged))]))
