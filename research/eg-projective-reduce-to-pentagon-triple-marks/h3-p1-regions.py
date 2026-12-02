from itertools import combinations
from collections import Counter
import json, gzip, base64
V=tuple(range(1,7));ids=(0,*V)
E=lambda a,b:tuple(sorted((a,b)))
def es(C):return [E(i,j) for i,j in zip(C,C[1:]+C[:1])]
ring=set(es(V));Chord=sorted(set(combinations(V,2))-ring)
pre=tuple((0,i,i%6+1) for i in V)
def norm(r):return min(u[i:]+u[:i] for u in (r,r[::-1]) for i in range(len(r)))
def linkok(c,v,Q):
 adj=Counter()
 for f in c:
  for i,x in enumerate(f):
   if x==v:adj[E(f[i-1],f[(i+1)%len(f)])]+=1
 if len(adj)!=len(Q[v]) or any(x!=1 for x in adj.values()):return False
 if Counter(t for p in adj for t in p)!={x:2 for x in Q[v]}:return False
 a={next(iter(adj))[0]}
 while True:
  b=a|{v for ij in adj if a.intersection(ij) for v in ij}
  if b==a:return a==Q[v]
  a=b
out=[]
for k in range(7):
 counts=Counter()
 for J in combinations(Chord,k):
  if any(sum(v in e for e in J)>2 for v in V):continue
  cap=Counter({a:1 for a in ring});cap.update({a:2 for a in J});G=ring|set(J)
  adj={v:{w for w in V if E(v,w) in G} for v in V}
  Gout={v:adj[v]|{0} for v in V}
  for b in (k,k+1): # number of outside boundary walks after 6 forced triangles
   if not b:continue
   maxlen=sum(cap.values())-3*(b-1)
   opts={}
   def path(a):
    if len(a)>=3 and a[0] in adj[a[-1]] and a[-2]!=a[0] and a[-1]!=a[1]:
     C=norm(a)
     if C not in opts:
      q=Counter(es(C))
      if not q-cap:opts[C]=q
    if len(a)<maxlen:
     for w in adj[a[-1]]:
      if len(a)>1 and w==a[-2]:continue
      path(a+(w,))
   for v in V:path((v,))
   opts=list(sorted(opts.items()))
   def rec(i,b,rem,faces):
    if not b:
     if rem:return
     if all(linkok(pre+tuple(faces),v,Gout) for v in V):
      out.append((J,faces));counts[tuple(sorted(map(len,faces)))]+=1
     return
    lim=sum(rem.values())-3*(b-1)
    for k in range(i,len(opts)):
     C,t=opts[k]
     if len(C)>lim or t-rem:continue
     rec(k,b-1,rem-t,faces+[C])
   rec(0,b,cap,[])
 print(k,counts,flush=True)
assert len(out)==339
assert json.loads(json.dumps(out))==json.loads(gzip.decompress(base64.b64decode(open('h3-p1-regions.json.gz.b64','rb').read())))
