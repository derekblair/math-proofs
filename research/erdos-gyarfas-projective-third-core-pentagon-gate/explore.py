from itertools import combinations_with_replacement,product
Z=((0,0),(1,2),(2,6),(3,6),(3,14),(5,14))
BAD=(4,8,16,32,64)
A=(0,0,0,1)
BOUNDS=range(5,9)
def bounds(t):
  return len(t)+sum(Z[x][0] for x in t),len(t)+sum(Z[x][1] for x in t)
def ok(t):
  lo,hi=bounds(t)
  return all(not lo<=p<=hi for p in BAD)
def diff(a,b):
  a=list(a)
  for x in b:
    if x not in a:return None
    a.remove(x)
  return tuple(a)
def cand(d,e):
  return [a for a in combinations_with_replacement(range(6),d) if ok(a) and diff(a,e) is not None and ok(a+diff(A,e))]
def third(a,b): # join the two sectors to obtain the exterior route.
  if a==b and a<2:return a
  if a==b and a in (2,4):return a+1
  if (min(a,b),max(a,b)) in ((2,3),(4,5)):return min(a,b)
  return None
def meeting(F,G,v,u,w):
  R=[]
  for a in set(diff(F,(v,u))):
    for b in set(diff(G,(v,w))):
      t=third(a,b)
      if t is None:continue
      U=diff(F,(v,a))+diff(G,(v,b))+(v,t)
      if not ok(U):continue
      W=diff(A,(v,))+diff(F,(v,u,a))+diff(G,(v,w,b))+(t,)
      if ok(W):R.append((a,b,bounds(U),bounds(W)))
  return R
if __name__=='__main__':
 for d in BOUNDS:
  for e in ((0,0),(0,1)):
   print('cands',d,e,[(''.join(map(str,F)),bounds(F)) for F in cand(d,e)])
 for d,k in product((5,6,7),repeat=2):
  survivors=[]
  for F,G in product(cand(d,(0,0)),cand(k,(0,1))):
   R=meeting(F,G,0,0,1)
   if R:survivors.append((''.join(map(str,F)),''.join(map(str,G)),R))
  print('transition',d,k,len(survivors),survivors)
