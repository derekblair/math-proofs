import json,itertools as it
from collections import Counter
D=json.load(open('base_c7.json'));X=set(D['X']);N=7**5
powers=[7**j for j in range(5)]
def nb(i):
 x=[(i//v)%7 for v in powers]
 return it.product(*[(((v-1)%7)*w,v*w,((v+1)%7)*w) for v,w in zip(x,powers)])
def close(i):return (sum(v) for v in nb(i))
def hood(S):return set().union(*(set(close(i)) for i in S))
H,V=hood(D['PH']),hood(D['PV']);bad=H&V
neutral=lambda x:int(x not in H and x not in V)
allowed=set(range(N))-bad
assert X<=allowed and all(set(close(i))&X=={i} for i in X)
X0=X.copy()
def score(S):return len(S),sum(map(neutral,S))
print('baseline',score(X),'allowed',len(allowed),flush=True)

I=set(D['I0']);H0=set(D['PH']);V0=set(D['PV'])
B=set(H0)|set(V0)
NH=hood(H0);NV=hood(V0)
P=[]
for z in set(range(N))-I:
 S=set(close(z))&I
 if len(S)!=1:continue
 a=next(iter(S))
 P.append((a,z))
print('all pairs',len(P))
passed=[]
for a,b in P:
 if a in B or b in B:continue
 for u,v in ((a,b),(b,a)):
  nu=set(close(u));nv=set(close(v))
  if nu&H0 or nv&V0 or X&(nu|NH)&(nv|NV):continue
  q=(a,b,u,v)
  Hx=X&(NH|nu);Vx=X&(NV|nv);Ox=X-Hx-Vx
  passed.append((len(Ox),len(Hx),len(Vx),q))
print('1-add',len(passed), sorted(passed,reverse=True)[:10])
count=Counter()
for choices in it.product((0,1),repeat=8):
 H={p[c] for p,c in zip(P,choices)};V={p[1-c] for p,c in zip(P,choices)}
 if any(set(close(x))&H!={x} for x in H) or any(set(close(x))&V!={x} for x in V):continue
 U=hood(H)&X;W=hood(V)&X
 if U&W:continue
 count[(len(U),len(W))]+=1
print(count)

assert len(P)==8 and count=={(19,26):1,(26,19):1}
