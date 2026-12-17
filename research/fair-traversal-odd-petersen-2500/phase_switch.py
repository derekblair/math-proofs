#!/usr/bin/env python3
"""Look for the same decreasing alternating switch at several parameters."""
from phase_exact import build, classes
import sys
a0 = int(sys.argv[1]) if len(sys.argv)>1 else 43
b=24
D,E=([(-2,11),(-2,15),(-1,19),(0,18),(1,16),(3,10)],[(-2,13),(-1,5)])
if a0==41:
    D,E=([(-3,7),(-2,1),(-2,11),(3,2),(4,6),(5,12)],[(3,14),(4,19)])
states=[build(a0+2*b*j,b,D,E) for j in range(4)]

def adj(n,k,u):
 s,x=divmod(u,n);d=k if s else 1
 return (s*n+(x+d)%n,s*n+(x-d)%n,(1-s)*n+x)
def code(n,k,v):
 l,x=divmod(v,n)
 return (l,)+min(((i,j) for j in range(-50,51) for p in ((x-j*k)%n,) for i in (p,p-n)),key=lambda z:abs(z[0])+abs(z[1]))
def word(n,k,cycle):
 w=[code(n,k,cycle[0])]
 for u,v in zip(cycle,cycle[1:]):
    l,i,j=w[-1]
    if l!=v//n:w.append((1-l,i,j))
    elif l:w.append((l,i,j+(1 if (v-u)%n==k else -1)))
    else:w.append((l,i+(1 if (v-u)%n==1 else -1),j))
 return w
def toggled(M,w):
 n,k,p,q,F=M
 v=[l*n+(i+j*k)%n for l,i,j in w]
 if len(set(v))!=len(w):return None
 zz=list(zip(v,v[1:]+v[:1]))
 for h,(u,v) in enumerate(zz):
    if v not in adj(n,k,u) or ((v in F[u]) != bool(h%2)):return None
 FF=F[:]
 for u,v in zz:
    FF[u]=set(F[u]);FF[v]=set(F[v])
 for u,v in zz:
    FF[u]^={v};FF[v]^={u}
 return (n,k,p,q,FF)
def improve(states):
 n,k,p,q,F=states[0]
 comp=sorted(classes(F),key=len)
 initial=[len(classes(M[-1])) for M in states]
 for lim in range(8,23,2):
    for C in comp[:-1]:
      for u in sorted(C):
       for v in adj(n,k,u):
        if v in C or v in F[u]:continue
        seq=[u,v];S=set(seq)
        def visit(x):
          present=len(seq)%2==0
          for y in (F[x] if present else (y for y in adj(n,k,x) if y not in F[x])):
            if y==u and present and len(seq)>=lim:
               ww=word(n,k,seq)
               NN=[toggled(M,ww) for M in states]
               if all(NN):
                  after=[len(classes(M[-1])) for M in NN]
                  if all(a<b for a,b in zip(after,initial)):
                     return (ww,NN,after)
            elif y not in S and len(seq)<lim:
               seq.append(y);S.add(y)
               sol=visit(y)
               if sol:return sol
               seq.pop();S.remove(y)
          return None
        sol=visit(v)
        if sol:return sol
    print("miss",lim,initial,flush=True)
for j in range(12):
 r=improve(states)
 if not r:break
 w,states,after=r
 print(w,after,flush=True)
 if max(after)==1:break
