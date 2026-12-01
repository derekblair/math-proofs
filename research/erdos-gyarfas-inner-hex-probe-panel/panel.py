from itertools import product,permutations,combinations
from windows import supports,PWR,pairs,match,paths
E7=('va','ab','bw','cv','wd','ac','cu','ud','db')
E15=tuple((i+a,i+b) for i in ('A','B') for a,b in E7)+(('Av','Bv'),('Aw','z'),('z','Bw'))
def graph(E):
 g={}
 for a,b in E:g.setdefault(a,set()).add(b);g.setdefault(b,set()).add(a)
 return g
def plen(g,a,b):
 out=set()
 def dfs(x,U):
  if x==b:out.add(len(U)-1);return
  for y in sorted(g[x]-U):dfs(y,U|{y})
 dfs(a,{a});return out
def cyc(g,t):
 def go(L):
  if len(L)==t:return L[0] in g[L[-1]]
  return any(go(L+(x,)) for x in g[L[-1]] if x>L[0] and x not in L)
 return any(go((x,)) for x in g)
def prop(g):
 assert all(not cyc(g,t) for t in PWR if t<=len(g))
def embed(g):
 H=tuple(sorted(g))
 def faces(pos):
  U={(a,b) for a in g for b in g[a]};F=[]
  while U:
   s=min(U);x,y=s;L=[]
   while (x,y) in U:
    L.append(x);U.remove((x,y));R=pos[y];x,y=y,R[(R.index(x)+1)%3]
   assert (x,y)==s
   F.append(tuple(L))
  return F
 P=[tuple(sorted(g[i])) for i in H]
 for z in product((0,1),repeat=len(H)-1):
  pos=dict(zip(H,(P[0],)+tuple(p if not s else p[::-1] for p,s in zip(P[1:],z))))
  F=faces(pos)
  if len(F)==2+len(g)//2:
   assert len(g)-sum(map(len,g.values()))//2+len(F)==2
   assert all(len(L)==len(set(L)) for L in F)
   return F,pos
C=(('vertex',None,('s','s','s')) ,('triangle',graph(('ab','bc','ca')),('a','b','c')),
   ('H7',graph(E7),('u','v','w')),('H15',graph(E15),('z','Bu','Au')))
def connectivity(g):
 for D in combinations(g,2):
  q=[min(set(g)-set(D))];U=set(q)
  for v in q:
   for w in g[v]-U-set(D):U.add(w);q.append(w)
  assert len(U)==len(g)-2
completions=[]
for name,g,P in C:
 if g is None:continue
 prop(g);s={a:set(B) for a,B in g.items()};s['*']=set(P)
 for a in P:s[a].add('*')
 assert all(len(q)==3 for q in s.values());connectivity(s)
 F,pos=embed(s);assert F
 completions.append((name,g,P,s,pos))
 print(name,'star completion',len(s),len(F),'port paths',[sorted(plen(g,a,b)) for a,b in combinations(P,2)],flush=True)
def pcs(id,slot):
 name,g,P=C[id]
 if g is None:return ({0},{0},{0})
 a,b,c=tuple(permutations(P))[slot]
 return tuple(plen(g,x,y) for x,y in ((b,c),(a,b),(a,c)))
assert supports(0)==supports(1)
W,F=supports(0)
from collections import Counter
def b_sum(a,b,k=0):return {x+y+k for x in a for y in b}
def exclude(A,B,typ):
 return {s for s in A if all(s+b+typ not in PWR for b in B)}
def eb_direct(l,r,a,b):
 E=[];U=[]
 for i,t,s in ((l,a,'L'),(r,b,'R')):
  name,g,P=C[i]
  if g is not None:
   E.extend((s+x,s+y) for x in g for y in g[x] if x<y)
  U+=list(s+x for x in tuple(permutations(P))[t])
 E.append((U[0],U[3]));H=graph(E);Q=(U[1],U[2],U[4],U[5])
 R={p:plen(H,Q[p[0]],Q[p[1]]) for p in pairs}
 j=tuple(paths(H,Q[p],Q[q]) for p,q in ((0,1),(2,3)))
 S={len(x)+len(y)-2 for x in j[0] for y in j[1] if set(x).isdisjoint(y)}
 j1=tuple(paths(H,Q[p],Q[q]) for p,q in ((0,3),(1,2)))
 assert not any(set(x).isdisjoint(y) for x in j1[0] for y in j1[1])
 return R,S
counts=Counter();best=[]
for caps in match:
 i,j=caps
 for l,r in product(range(len(C)),repeat=2):
  for a,b in product(range(6),repeat=2):
   u,v=pcs(l,a),pcs(r,b)
   N={i:u[0],j:v[0]}
   for x,y in product(range(2),repeat=2):N[tuple(sorted((i[x],j[y])))]=b_sum(u[x+1],v[y+1],1)
   O=b_sum(u[0],v[0]); # the only possible probe packing uses groups separately
   p={h:exclude({d-z-2 for d in PWR for z in S if d-z>2},W[h],2) for h,S in N.items()}
   # actual exterior must pair like cap (opposite to the interior matching).
   q=exclude({d-z-4 for d in PWR for z in O if d-z>=6},F[caps],4)
   if caps==match[0] and a==1 and b==4:assert eb_direct(l,r,a,b)==(N,O)
   n=sum(map(len,p.values()))+len(q)
   counts[n]+=1
   best.append((n,caps,C[l][0],C[r][0],a,b,p,q))
extra=[]
for name,H,port,s,pos in completions:
 for a in port:
  R=tuple(x for x in s if x not in ('*',a))
  K={x:s[x]&set(R) for x in R}
  def next_two(x,y):
   q=pos[x];i=q.index(y)
   return (q[(i+1)%3],q[(i+2)%3])
  Q=next_two('*',a)+next_two(a,'*')
  assert all(x in K for x in Q)
  assert all(len(v)+Q.count(x)==3 for x,v in K.items())
  prop(K)
  for j,d in product(range(4),(1,-1)):
   v=tuple(Q[(j+d*i)%4] for i in range(4))
   N={i:plen(K,v[i[0]],v[i[1]]) for i in pairs}
   pp={i:paths(K,v[i[0]],v[i[1]]) for i in pairs}
   L={match0:{len(x)+len(y)-2 for x in pp[match0[0]] for y in pp[match0[1]] if set(x).isdisjoint(y)} for match0 in match}
   P={p:exclude({d-z-2 for d in PWR for z in S if d-z>2},W[p],2) for p,S in N.items()}
   T={('pack',matching):exclude({d-z-4 for d in PWR for z in L[compat] if d-z>=6}, F[compat],4) for matching,compat in (match,match[::-1])}
   events={(p,l) for p,S in (P|T).items() for l in S}
   extra.append((name,a,j,d,v,events))
print('cyclic connector deletion gauges',len(extra),'min unexcluded events',min(len(e) for _,_,_,_,_,e in extra))
print('test probes',sum(counts.values()),'minimum unexcluded events',min(counts))
for X in sorted(best,key=lambda x:x[0])[:8]:
 n,g,l,r,a,b,p,q=X
 print('best',n,g,l,r,a,b,[(I,sorted(J)) for I,J in sorted(p.items())],sorted(q))
for caps in match:
 Q=[({(i,l) for i,V in p.items() for l in V}|{('pack',l) for l in k}) for n,c,l,r,a,b,p,k in best if c==caps]
 I=set.intersection(*Q)
 print('common event obstruction',caps,sorted(I,key=str),flush=True)
T=({(i,l) for i,V in p.items() for l in V}|{(('pack',match[1-match.index(c)]),l) for l in k} for n,c,l,r,a,b,p,k in best)
Z=list(T)+[e for *_,e in extra];full=(1<<len(Z))-1
h={}
for i,Q in enumerate(Z):
 for x in Q:h[x]=h.get(x,0)|(1<<i)
xs=sorted(h,key=lambda x:(-h[x].bit_count(),repr(x)))
for k in range(1,5):
 from functools import reduce
 R=next((s for s in combinations(xs,k) if reduce(int.__or__,(h[x] for x in s),0)==full),None)
 if R is not None:
  print('minimum abstract panel hitting set',k,R,'probe assignments',len(Z),'distinct event clauses',len(set(map(frozenset,Z))));break
def conflicts(x,y):
 I,a=x;J,b=y
 if I==J and I in pairs and min(a,b)==1 and a+b in PWR:return True
 return False
pairs_hit=[s for s in combinations(xs,2) if (h[s[0]]|h[s[1]])==full]
print('all 2-event hits',len(pairs_hit),'length-one conflicts',sum(conflicts(*s) for s in pairs_hit))
for s in pairs_hit:
 if not conflicts(*s):print('unexcluded hit',s)
no_unit=[x for x in xs if x not in (((0,2),1),((1,3),1))]
def conflict(x,y):
 if conflicts(x,y):return True
 (p,a),(q,b)=x,y
 if a==b==1 and p in pairs and q in pairs and len(set(p)&set(q))==1:
  r=tuple(sorted(set(p)^set(q)))
  if any(s+4 in PWR for s in W[r]):return True
 return False
from functools import reduce
# A 3-set must hit the smallest single clause. Deduplicate candidates.
cl=min(Z,key=lambda e:(len(e),repr(sorted(e,key=repr))))
good=[]
for x in sorted(set(no_unit)&cl,key=repr):
 ux=h[x]
 for i,y in enumerate(no_unit):
  if y==x or conflict(x,y):continue
  uy=ux|h[y]
  for z in no_unit[i+1:]:
   if z==x or conflict(x,z) or conflict(y,z):continue
   if uy|h[z]==full:good.append(tuple(sorted((x,y,z),key=repr)))
good=sorted(set(good),key=repr)
print('unit-free triple-hits after elementary union-cycle conflicts',len(good),'example',good[:1],flush=True)
units={((0,2),1),((1,3),1)}
assert pairs_hit and all(not units.isdisjoint(s) for s in pairs_hit)
assert good
for n in (14,20,32,64,128):
 D=set(no_unit)
 D={x for x in D if x[1]<=n-(1 if x[0] in pairs else 2)}
 misses=sum(int(not (A&D)) for A in Z)
 combos=[s for s in good if set(s)<=D]
 print('size filter',n,'empty one-probe clauses',misses,'unit-free 3-hit count',len(combos),'example',combos[:1])
