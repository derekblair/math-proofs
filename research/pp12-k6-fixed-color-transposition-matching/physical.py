"""Separate multiplicity recursion, literal lifted colors, star gauge, physical permutations."""
from itertools import combinations,permutations,product
from collections import Counter
import sys
from doubled import V,E,I,matchings,X
NV=tuple(range(12))
ALL=(1<<15)-1
FIX=tuple((2*i,2*i+1)for i in V)
S=[sum(1<<I[e]for e in M)for M in matchings]
K=[tuple(I[e]for e in M)for M in matchings]
def quotient_covers():
    supply=[2]*15; chosen=[]
    future=[[sum(e in K[j]for j in range(i,15))*2 for e in range(15)]for i in range(16)]
    ans=[]
    def run(i):
       if any(s>r for s,r in zip(supply,future[i])):return
       if i==15:
          assert not any(supply);ans.append(tuple(chosen));return
       for m in range(min(supply[e]for e in K[i])+1):
          for e in K[i]:supply[e]-=m
          chosen.append(m);run(i+1);chosen.pop()
          for e in K[i]:supply[e]+=m
    run(0);return ans
def quotient_action(m,p):
    M=tuple(sorted(tuple(sorted(p[x]for x in e))for e in matchings[m]))
    return X[M]
def shape_types():
    A=set(quotient_covers());assert len(A)==27
    out=[]
    while A:
       q=min(A)
       base=tuple(i for i,n in enumerate(q)for _ in range(n))
       seen={}
       for p in permutations(V):
          L=tuple(quotient_action(m,p)for m in base)
          v=tuple(L.count(m)for m in range(15))
          seen.setdefault(v,[]).append(p)
       assert set(seen)<=A
       A-=seen.keys()
       out.append((q,base,seen[q],len(seen)))
    assert len(out)==3
    return out
def literal_color(m,profile):
    s=[]
    for a,b in matchings[m]:
       z=profile>>I[a,b]&1
       s.extend(((2*a,2*b+z),(2*a+1,2*b+(1^z))))
    return tuple(sorted(s))
def make(q,L,z):
    seen=set();R=[]
    for m in L:
       w=0
       for e in K[m]:
          w|=((z>>e&1)^(e in seen))<<e;seen.add(e)
       R.append(literal_color(m,w))
    return (FIX,)+tuple(sorted(R))
def extract(F,q):
    own=[[]for _ in range(15)]
    for M in F:
       if M==FIX:continue
       assert len(M)==6
       E0=tuple(sorted({(a//2,b//2)for a,b in M}))
       assert E0 in X
       w=0
       for a,b in M:w|=((a^b)&1)<<I[a//2,b//2]
       own[X[E0]].append(w)
    assert tuple(map(len,own))==q
    return own
EDGE_STAR=[I[0,i]for i in range(1,6)]
CUT=[sum(1<<I[e]for e in E if j in e)for j in range(1,6)]
def star(z):
    for i,x in enumerate(EDGE_STAR):
       if z>>x&1:z^=CUT[i]
    return z
def signature(F,q):
    own=extract(F,q);z=0;vis=0
    R=[]
    for m,n in enumerate(q):
       if not n:continue
       if n==2:R.append(S[m]);assert own[m][0]^own[m][1]==S[m]
       z|=own[m][0]&~vis;vis|=S[m]
    assert vis==ALL
    out=set()
    for bits in product(range(2),repeat=len(R)):
       u=z
       for k,b in zip(R,bits):
          if b:u^=k
       out.add(star(u))
    return min(out)
def permute(F,p):
    v=[2*p[u//2]+(u%2)for u in NV]
    return tuple(tuple(sorted(tuple(sorted((v[a],v[b])))for a,b in M))for M in F)
def main(path):
    roster=[[]for _ in range(3)]
    for row in open(path):
       i,*x=map(int,row.split())
       F=tuple(tuple(zip(x[k:k+12:2],x[k+1:k+12:2]))for k in range(0,132,12))
       assert sorted(e for f in F for e in f)==list(combinations(NV,2))
       roster[i].append(F)
    for i,(q,L,H,s) in enumerate(shape_types()):
       D=[x for x in range(1<<15)if all(not(x>>e&1)for e in EDGE_STAR)]
       assert len(D)==1024
       grows=[S[m]for m,n in enumerate(q)if n==2]
       flips={sum(e for e,t in zip(grows,b)if t)for b in product(range(2),repeat=len(grows))}
       # Distinct doubled colors are edge-disjoint. A gauge outside the marked
       # common flip would stabilize a factorization iff its cut is one such sum.
       g={star(x)^x for x in range(1<<15)}
       assert len(g)==32 and g&flips=={0}
       Q={signature(make(q,L,z),q)for z in D}
       orig=len(Q)
       ST=Counter();free={}
       while Q:
          z=min(Q);F=make(q,L,z)
          O={signature(permute(F,p),q)for p in H}
          assert O<=Q and z in O and len(H)%len(O)==0
          Q-=O
          ST[len(H)//len(O)]+=1
          if len(O)==len(H):
              for k in O:free[k]=z
       choices=[free[signature(F,q)]for F in roster[i]]
       assert len(choices)==len(set(choices)) and set(choices)==set(free.values())
       print(i,orig,len(H),dict(sorted(ST.items())),len(choices))
if __name__=='__main__':main(sys.argv[1])
