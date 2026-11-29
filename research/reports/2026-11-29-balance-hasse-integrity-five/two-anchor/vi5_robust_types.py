from itertools import combinations, permutations, product
from collections import Counter
from functools import cache

def getcl(V,E):
    cl=set(E)
    for k in V:
      for i in V:
        if (i,k) in cl:
          cl.update((i,j) for j in V if (k,j) in cl)
    return cl

def isconn(V,E):
    if not V:return False
    D={min(V)}
    while True:
        Q=D|{k for i,j in E for h,k in [(i,j),(j,i)] if h in D and k in V}
        if D==Q:return len(Q)==len(V)
        D=Q

def typ(k):
    V=tuple(range(k+1)); R=V[1:]; out=set()
    for bits in product((0,1),repeat=len(V)*(len(V)-1)//2):
        E=tuple(e for e,b in zip(combinations(V,2),bits) if b)
        C=getcl(V,E)
        H={(i,j) for i,j in E if not any((i,t) in C and (t,j) in C for t in V)}
        if not isconn(V,H):continue
        # List all possible anchor labels from natural order.
        for a in V:
          rest=set(V)-{a}
          if not isconn(rest,H):continue
          key=min(tuple(sorted((d[i],d[j]) for i,j in H))
                  for p in permutations(rest)
                  for d in [{x:j for j,x in enumerate((a,)+p)}])
          out.add(key)
    return sorted(out)

def robust(V,E,A,marked=False):
    C=getcl(V,E)
    D={i:{j for j in V if (j,i) in C} for i in V}
    U={i:{j for j in V if (i,j) in C} for i in V}
    chain=lambda W: all((x,y) in C or (y,x) in C for x,y in combinations(W,2))
    def status(i):return 0 if i==A else -1 if i in D[A] else +1 if i in U[A] else 2
    pairs=[]
    for i,j in combinations(V,2):
        if j in D[i] or j in U[i]:continue
        if not marked and (i==A or j==A or status(i)!=status(j)):continue
        if (D[i]==D[j] and chain(U[i]-U[j]) and chain(U[j]-U[i])) or (U[i]==U[j] and chain(D[i]-D[j]) and chain(D[j]-D[i])):
            pairs.append((i,j))
    return pairs

def assemble(cats):
    E=[];n=1
    for k,H in cats:
        E.extend((0 if i==0 else n+i-1,0 if j==0 else n+j-1) for i,j in H);n+=k
    return tuple(range(n)), E

if __name__=='__main__':
 C=[]
 for k in range(1,5):
    F=typ(k); B=[(k,H) for H in F if not robust(range(k+1),H,0)]
    print(k,len(F),len(B),'cyc surviving:',sum(len(H)>k for _,H in B));C+=B
 print('total',len(C))
 for i,(k,H) in enumerate(C):print(i,k,len(H)>k,H)
 F=[]
 for i,j in combinations(range(len(C)),2):
    if robust(*assemble([C[i],C[j]]),0): F.append((i,j))
 print('incompatibilities',len(F))
 adj={i:set() for i in range(len(C))}
 for i,j in F:adj[i].add(j);adj[j].add(i)
 n=Counter(); cyc=Counter(); demo={}
 def go(W,X):
   n[len(W)]+=1
   if any(len(C[i][1])>C[i][0] for i in W):cyc[len(W)]+=1;demo[len(W)]=W
   for j,i in enumerate(X):go(W+[i],[k for k in X[j+1:] if k not in adj[i]])
 go([],list(range(len(C))))
 print('n',sum(n.values()),sorted(n.items()))
 print('cyclic',sum(cyc.values()),sorted(cyc.items()))
 print('largest cyclic examples',demo)
