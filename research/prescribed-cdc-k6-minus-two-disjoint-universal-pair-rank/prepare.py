from itertools import combinations,permutations,product
from collections import defaultdict
from pathlib import Path
import sys
M={(0,1),(2,3)}
E=tuple(x for x in combinations(range(6),2) if x not in M)
P=tuple(tuple(E.index(tuple(sorted((p[a],p[b])))) for a,b in E) for p in permutations(range(6))
        if {tuple(sorted((p[a],p[b]))) for a,b in M}==M)
assert len(P)==16
def mv(w,p):
 a,b,k=w;x,y=p[a],p[b]
 return (x,y,1) if k else (min(x,y),max(x,y),0)
def act(S,p):return tuple(sorted(mv(g,p) for g in S))
def canon(S):return min(act(S,p) for p in P)
def used(S):return set(t for w in S for t in w[:2])
G=sorted(g for a,b in combinations(range(13),2) for g in ((a,b,0),(a,b,1),(b,a,1)))
def write(f,X):
 with open(f,'w') as out:
  for h in X:print(*(u for g in h for u in g),file=out)
def unpack(l,n):
 s=l.split()
 S=tuple(tuple(map(int,s[i:i+3])) for i in range(1,3*n,3))
 return S,tuple(map(int,s[1+3*n:] if s[0]=='HARD' else s[1+3*n:3+3*n]))
def cap(S,r,x,a,b):
 return tuple((*g,x,a,b) if i==r else (*g,-1,0,0) for i,g in enumerate(S))
def cap_choices(S):
 return [cap(S,r,x,a,b) for r,x,a,b in product(range(len(S)),sorted(set(range(13))-used(S)),range(2),range(2))]
mode=sys.argv[1]
if mode=='pairs':
 S=set();n=0
 for a,b in combinations(G,2):
  if set(a[:2])&set(b[:2]):continue
  S.add(canon((a,b)));n+=1
 assert n==19305 and len(S)==1318
 write('PAIR.in',sorted(S))
elif mode=='triples':
 A=set()
 for l in Path('PAIR.out').read_text().splitlines():
  if not l.startswith('case '):continue
  s,(a,b)=unpack(l,2)
  if a>=b:A.add(s)
 assert len(A)==89
 B={act(h,p) for h in A for p in P}
 adj=defaultdict(set)
 for g,h in B:
  adj[g].add(h);adj[h].add(g)
 T=set();n=0
 for g in G:
  for h,q in combinations(sorted(a for a in adj[g] if a>g),2):
   if q in adj[h]:
    n+=1;T.add(canon((g,h,q)))
 assert len(T)==405
 # Independent triangle count by direct combination on labelled group triples.
 assert n==sum(all(p in B for p in combinations(S,2)) for S in combinations(G,3))
 write('TRI.in',sorted(T));write('TRI-CHECK.in',[[(*g,-1,0,0) for g in h] for h in sorted(T)])
 Pairs=[q for t in sorted(A) for q in cap_choices(t)]
 assert len(Pairs)==6408 and len(set(Pairs))==len(Pairs)
 write('ONE-CAP.in',Pairs)
 print('labelled pairwise-hard triples',n,'orbits',len(T),flush=True)
elif mode=='caps':
 A={}
 for l in Path('TRI.out').read_text().splitlines():
  if l.startswith('HARD '):
   t,(w,)=unpack(l,3);A[t]=w
 B={}
 for l in Path('TRI-CHECK.out').read_text().splitlines():
  if l.startswith('HARD '):
   s=tuple(map(int,l.split()[1:]))
   h=tuple(tuple(s[i:i+3]) for i in (0,6,12));B[h]=s[-1]
 assert A==B and len(A)==6 and all(all(g[2]==0 for g in t) for t in A)
 U={act(h,p) for h in A for p in P}
 assert len(U)==60
 # For a hypothetical fourth group, each of the three pairs in an
 # existing hard triple must extend with the SAME fourth group.
 comp=defaultdict(set)
 for t in U:
  for h in combinations(t,2):
   u=next(x for x in t if x not in h);comp[h].add(u)
 assert all(not set.intersection(*(comp[h] for h in combinations(t,2))) for t in U)
 # Independent explicit extension scan, retaining record count.
 n=0
 for t in U:
  for r,s in combinations(set(range(13))-used(t),2):
   for q in ((r,s,0),(r,s,1),(s,r,1)):
    n+=1;assert not all(m in U for m in combinations(tuple(sorted((*t,q))),3))
 assert n==3780
 Caps=[q for t in sorted(A) for q in cap_choices(t)]
 assert len(Caps)==504 and len(set(Caps))==len(Caps)
 write('TRI-CAP.in',Caps)
 print('six hard triple orbits, 60 labelled; all 3780 disjoint one-group extensions checked, no hard quadruple',flush=True)
else:raise SystemExit(2)
