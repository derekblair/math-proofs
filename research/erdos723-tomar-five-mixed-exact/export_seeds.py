"""Independent exact enumeration of all mixed five-plane zero-star seeds."""
from itertools import combinations, permutations, product
from pathlib import Path
from collections import Counter
from orbit_audit import E,V,W,G,Q,move,perms_on_edges
L=list(map(int,Path('MIX5.txt').read_text().split()))[1:]
assert len(L)==40 and L[:6]==[0]*6
base=[{p for p in range(40)if L[p]>>i&1}for i in range(5)]
assert list(map(len,base))==[13]*5
def mask(A):return sum(1<<i for i in A)
def valid(q):
 c=[len(set(q)&b)for b in base]
 return len(set(q))==4 and all(i in (1,4)for i in c)and c.count(4)<=2
def pairmask(q):
 return frozenset(combinations(sorted(q),2))
RS=[L.index(16|mask(p))for p in V]
AA=[[x for x in range(40)if L[x]==(15^mask(p))]for p in V]
AS=[[x for x in range(40)if L[x]==(1<<i)]for i in range(4)]
C=[x for x in range(40)if L[x]==16]
(d,)= (x for x in range(40)if L[x]==15)
B=[(2*i,2*i+1,d,p)for i,p in enumerate(C)]
B.extend((d,*A,L.index((1<<i)|16))for i,A in enumerate(AS))
assert len(B)==7 and all(map(valid,B))
fixed=set()
for q in B:
 P=pairmask(q);assert not fixed&P
 fixed.update(P)
slots=[(j,i)for j,p in enumerate(V)for i in range(4)if i not in p]
fix={min((p for p in slots if p[1]==i))for i in range(4)}
variables=[p for p in slots if p not in fix];assert len(variables)==8
WG=[(p,perms_on_edges(p,E)) for p in permutations(range(6))
 if all(p[2*k]//2==p[2*k+1]//2 for k in range(3))]
GG=[(p,perms_on_edges(p,V)) for p in permutations(range(4))]
counts=[];pieces=[];valid_bits=[]
for q in Q:
 H={tuple(q.index(tuple(sorted((p[a],p[b]))))for a,b in q)for p in W if move(q,p)==q}
 groups=0;fans=0;cla=[]
 for pi in permutations(range(6)):
  def remap(g,h):
   out=[None]*6
   for k in range(6):out[h[k]]=g[pi[k]]
   return tuple(out)
  if any(remap(g,h)<pi for g in G for h in H):continue
  groups+=1
  nz=[None]*6;used=set(fixed)
  for i,(a,b) in enumerate(q):
   r=pi[i]
   for edge,t in zip((a,b),AA[r]):
    row=(*E[edge],t,RS[r]);P=pairmask(row)
    assert not P&used and valid(row);used.update(P)
   nz[r]=tuple(sorted(set(range(6))-set(E[a])-set(E[b])))
   assert len(nz[r])==2
  acts=[]
  for p,w in WG:
   if move(q,w)!=q:continue
   h=tuple(q.index(tuple(sorted((w[a],w[b]))))for a,b in q)
   for g,t in GG:
    if any(pi[h[k]]!=t[pi[k]]for k in range(6)):continue
    reverse=[]
    for a,b in enumerate(t):
     assert {p[x]for x in nz[a]}==set(nz[b])
     reverse.append(int(p[nz[a][0]]!=nz[b][0]))
    acts.append((g,t,reverse))
  survived=0;row_bits=[]
  for v in product(range(2),repeat=8):
   values=dict(zip(variables,v));used2=used.copy()
   for j,p in enumerate(V):
    a,b=(i for i in range(4)if i not in p)
    for k,z in enumerate(nz[j]):
     row=(z,RS[j],AS[a][k^values.get((j,a),0)],AS[b][k^values.get((j,b),0)])
     P=pairmask(row);assert valid(row)
     if P&used2:break
     used2.update(P)
    else:continue
    break
   else:
    assert len(used2)==31*6
    # Six residual 0122 lines per zero, with 3 unique zero joins and
    # one of the 36 compatible depth-two pairs per line.
    dangling={(z,x)for z in range(6)for x in range(6,40)if (z,x)not in used2}
    R2=[x for x in range(40)if L[x].bit_count()==2]
    exact={(a,b)for a,b in combinations(R2,2)if not L[a]&L[b]}
    assert len(dangling)==108 and len(exact)==36 and not exact&used2
    assert all(sum(zz==z and L[x].bit_count()==1 for zz,x in dangling)==6 for z in range(6))
    assert all(sum(zz==z and L[x].bit_count()==2 for zz,x in dangling)==12 for z in range(6))
    for g,t,rev in acts:
     u={(t[j],g[a]):values.get((j,a),0)^rev[j] for j,a in slots}
     f={a:u[j,a]for j,a in fix}
     W1=tuple(u[j,a]^f[a]for j,a in variables)
     if W1<v:break
    else:
     survived+=1;row_bits.append(sum(x<<i for i,x in enumerate(v)))
  fans+=survived;pieces.append(survived);valid_bits.append(row_bits)
 counts.append((groups,fans));print('partition orbit',len(counts)-1,'labelled',groups,'fan seeds',fans)
assert sum(a for a,b in counts)==115
print('exact seeds by orbit',counts,'total',sum(b for a,b in counts))
print('fan seeds by 16-shard assignment',tuple(sum(pieces[i::16])for i in range(16)))
Path("SEED-BITS.txt").write_text("".join(" ".join(map(str,[len(x),*x]))+"\n" for x in valid_bits))
