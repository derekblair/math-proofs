from collections import Counter
from itertools import combinations
from pathlib import Path
import json,sys,time

def bits(mask):
 while mask:
  b=mask&-mask; yield b.bit_length()-1; mask^=b

def c8pair(g,A,B):
 n=len(g); H=[v|(((A>>i)&1)<<n)|(((B>>i)&1)<<(n+1)) for i,v in enumerate(g)]+[A,B]
 endpoint=n+1
 def walk(x,L,d):
  if d==7:return bool(H[x]>>endpoint&1)
  return any(walk(y,L^(1<<y),d+1) for y in bits(H[x]&L))
 return walk(endpoint,(1<<endpoint)-1,0)

def max_cliques(C):
 def visit(R,P,X):
  if not(P|X):
   yield R;return
  pivot=max(bits(P|X),key=lambda i:(C[i]&P).bit_count())
  for j in bits(P&~C[pivot]):
   b=1<<j
   yield from visit(R|b,P&C[j],X&C[j])
   P&=~b;X|=b
 yield from visit(0,(1<<len(C))-1,0)

degree_six = "--degree-six" in sys.argv[1:]
for k in (int(arg) for arg in sys.argv[1:] if arg != "--degree-six"):
 n=2*k
 failed=[int(l.split()[1]) for l in open(f'c8supportInside{k}.idu') if l.startswith('U ')]
 keys=set(failed)
 weights=[(m,0,m.bit_count()) for m in range(1<<n) if m.bit_count()<=7]
 weights += [(m,1<<i,m.bit_count()+1) for m,_,nb in weights if nb<7 for i in bits(m)]
 report=Counter();remaining=[];certs=[]
 for idx,line in enumerate(open(f'c8supportInside{k}.data')):
  if idx not in keys:continue
  A,B=line.split(';')
  _,z,*g=A.split();z=int(z);g=list(map(int,g))
  typ=[tuple(map(int,t.split(':'))) for t in B.split()]
  deg=[x.bit_count() for x in g];base=max([6 if degree_six else 7]+deg)
  bound=23 if degree_six else 7*base-21
  sl=[base-d for d in deg]
  C=[0]*len(typ)
  for i,j in combinations(range(len(typ)),2):
   if not c8pair(g,typ[i][0],typ[j][0]):C[i]|=1<<j;C[j]|=1<<i
  one=sum((1<<i) for i,(A,H) in enumerate(typ) if c8pair(g,A,A))
  data=[[A,H.bit_count()] for A,H in typ]
  use=([],[])
  for m,d,nw in weights:
   baseV=z+sum(sl[i] for i in bits(m))+sum(sl[i] for i in bits(d))
   if baseV>bound:continue
   use[0].append((m,d,baseV))
  for S in max_cliques(C):
   report['supports']+=1
   rows=[(a,v) for i,(a,v) in enumerate(data) if (S&~one)>>i&1]
   singles=[(a,v) for i,(a,v) in enumerate(data) if (S&one)>>i&1]
   for m,d,baseV in use[0]:
    if any((m&a).bit_count()+(d&a).bit_count()<v for a,v in rows):continue
    s=baseV+sum(max(0,v-(m&a).bit_count()-(d&a).bit_count()) for a,v in singles)
    if s<=bound:
     report['good']+=1;certs.append((idx,S,m,d));break
   else:
    report['bad']+=1;remaining.append((idx,S,one,len(typ),z,base))
  report['charts']+=1
 print(k,dict(report),'bad charts',len({z[0] for z in remaining}),remaining[:30],flush=True)
 Path(f'c8supportTypes{k}.rem').write_text(json.dumps(remaining)+'\n')
 Path(f'c8supportTypes{k}.cert').write_text(json.dumps(certs)+'\n')
