from itertools import combinations, permutations, product
from collections import Counter
from vi5_robust_types import getcl,isconn

def types(k, ordered):
 V=tuple(range(k+2)); out=set(); anchors=(0,1)
 for bits in product((0,1),repeat=len(V)*(len(V)-1)//2):
  C=getcl(V,tuple(e for e,b in zip(combinations(V,2),bits) if b))
  # Reconstruct reduced edges in induced block + anchors; forced anchor arc may be virtual.
  H={(i,j) for i,j in C if not any((i,t) in C and (t,j) in C for t in V)}
  for a,b in (combinations(V,2) if ordered else permutations(V,2)):
   if (((a,b) in C) != ordered) or ((b,a) in C): continue
   rest=set(V)-{a,b}
   if not isconn(rest,H):continue
   key=min(tuple(sorted((d[i],d[j]) for i,j in C))
            for p in permutations(rest) for d in [{x:j for j,x in enumerate((a,b)+p)}])
   out.add(key)
 return sorted(out)

def robust(V,C):
 D={i:{j for j in V if (j,i) in C} for i in V}
 U={i:{j for j in V if (i,j) in C} for i in V}
 chain=lambda W: all((x,y) in C or (y,x) in C for x,y in combinations(W,2))
 def status(i):return (tuple(a in D[i] for a in (0,1)),tuple(a in U[i] for a in (0,1)))
 for i,j in combinations(V[2:],2):
    if j in D[i] or j in U[i] or status(i)!=status(j):continue
    if (D[i]==D[j] and chain(U[i]-U[j]) and chain(U[j]-U[i])) or (U[i]==U[j] and chain(D[i]-D[j]) and chain(D[j]-D[i])):
      return (i,j)
 return None

def assemble(cats,ordered):
 E={(0,1)} if ordered else set();n=2
 for k,H in cats:
    E.update((i if i<2 else n+i-2,j if j<2 else n+j-2) for i,j in H);n+=k
 V=tuple(range(n))
 return V,getcl(V,E)

if __name__=='__main__':
 for ordered in (False,True):
  C=[]
  for k in (1,2,3):
    T=types(k,ordered);F=[(k,H) for H in T if not robust(tuple(range(k+2)),set(H))]
    print(ordered,k,len(T),len(F),flush=True); C+=F
  F=[(i,j) for i,j in combinations(range(len(C)),2) if robust(*assemble([C[i],C[j]],ordered))]
  print(ordered,len(C),'incompatibilities',len(F),flush=True)
  adj={i:set() for i in range(len(C))}
  for i,j in F:adj[i].add(j);adj[j].add(i)
  hist=Counter(); calls=0
  def go(W,X):
    global calls
    calls+=1
    hist[len(W)]+=1
    if calls >= 1000000:return
    for j,i in enumerate(X):
      if calls>=1000000:return
      go(W+[i],[k for k in X[j+1:] if k not in adj[i]])
  go([],list(range(len(C))))
  print(ordered,'families cut off at million',calls,hist,flush=True)
