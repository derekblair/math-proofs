from exact_c6 import *
def graph2(g,a,b,bridge):
 n=len(g)
 return tuple(g[i] | (((a>>i)&1)<<n) | (((b>>i)&1)<<(n+1)) for i in range(n))+(a|(int(bridge)<<(n+1)),b|(int(bridge)<<n))
def c6(g,a,b,bridge=False):
 h=graph2(g,a,b,bridge)
 return path(h,len(h)-1,len(h)-1,6)
def masks_clique(g,M):
 n=len(M);bans=[0]*n
 for i,j in combinations(range(n),2):
  if c6(g,M[i][0],M[j][0]):
   bans[i]|=1<<j;bans[j]|=1<<i
 return bans
for k,i,delta,g,z,T in left:
 bs=masks_clique(g,T)
 single={a for a,_ in T if c6(g,a,a)}
 rooms0=[delta-v.bit_count() for v in g]
 bnd=5*delta-10
 counts=Counter()
 still=[]
 @lru_cache(None)
 def cut(S):
  dom=[T[i] for i in bits(S)]
  uses=0
  for _,p in dom:uses|=p
  room=[v if uses>>i&1 else 0 for i,v in enumerate(rooms0)]
  s=z+sum(max(room[a],room[a+1],2*any(p&(3<<a)==(3<<a) for _,p in dom)) for a in range(0,len(g),2))
  if s<=bnd:
   counts['paired']+=1;return
  for m in range(1<<len(g)):
   for b in [0]+[1<<c for c in bits(m)]:
    cost=z+sum(rooms0[c] for c in bits(m))+sum(rooms0[c] for c in bits(b))
    if cost>bnd:continue
    sdf=[(a,y) for a,p in dom if (y:=p.bit_count()-(a&m).bit_count()-(a&b).bit_count())>0]
    if all(a in single for a,_ in sdf) and cost+sum(v for _,v in sdf)<=bnd:
     counts['charged' if sdf else 'dual']+=1
     if sdf:print('deficit',k,delta,m,b,sdf)
     return
  if not S or not (v:=max((bs[i]&S).bit_count() for i in bits(S))):
   counts['residual']+=1;still.append(dom);return
  i=next(i for i in bits(S) if (bs[i]&S).bit_count()==v)
  counts['split']+=1
  cut(S^(1<<i));cut(S&~bs[i])
 cut((1<<len(T))-1)
 print('route',k,i,delta,dict(counts))
 for d in still: print('open',k,i,delta,d)
