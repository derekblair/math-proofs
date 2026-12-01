from collections import Counter
from pathlib import Path
from functools import cache
from rich import prepare,Z,rowmode,scope
B=Path('breaks.txt').read_text().splitlines();R={};U={}
counts=Counter();by=Counter();options=Counter();n=0;ms={}
for line in Path('SCOPES.log').read_text().splitlines():
 k,g,m,r,s,nodes,models,upper,touches,who=line.split(); k,m,r=int(k),int(m),int(r)
 U[k,m]=int(upper)
 if s=='survives':assert len(who)==15 and who[m]=='Z' and who.count('Z')==1 and models=='1'
 assert g==B[k] and r==int(g[m]) and (k,m) not in R
 R[k,m]=s
 counts[s]+=1;by[r,s]+=1
E={(i,j) for i,g in enumerate(B) for j,d in enumerate(g) if g.count('6')==0 or (g.count('6')==1 and d=='6')}
assert E==R.keys() and len(E)==5478
@cache
def kit(g):
 return prepare(tuple(map(int,g)),False)[0]
for line in Path('BASELINE-SCOPES.log').read_text().splitlines():
 k,g,m,r,s,nn,c,u,w=line.split();k,m,r=int(k),int(m),int(r)
 assert s=='survives' and c=='1' and w[m]=='Z'
 assert U[k,m]<=int(u)
 if U[k,m]<int(u):counts['strictly_smaller_cartesian_product']+=1
 G=tuple(map(int,g));K=kit(g); F=tuple(1<<'5679XYZ'.index(t) for t in w)
 cut=False
 for slot,(J,base,rich,mode,P) in enumerate(K):
  if m not in J:continue
  a=J.index(m);V=tuple(F[j] for j in J)
  M=tuple(t for t in rowmode(mode,tuple(G[j] for j in J)) if t[a]==Z)
  S=tuple(t for t in rich if t[a]==Z)
  assert V in M and set(S)<=set(M)
  counts['touched_quintets']+=1; counts['before_word_options']+=len(M);counts['after_word_options']+=len(S)
  options[r,'before']+=len(M);options[r,'after']+=len(S)
  if V not in S:
   cut=True;counts['removed_old_witness_quintet']+=1
   ms.setdefault('example',(k,m,r,slot,''.join(w[j] for j in J),mode,P))
 if cut:
  counts['removed_old_witness_scope']+=1
  for h,t,x in ((g[1:]+g[:1],(m-1)%15,w[1:]+w[:1]),(g[::-1],14-m,w[::-1])):
   V=tuple(1<<'5679XYZ'.index(y) for y in x)
   assert any(t in J and tuple(V[j] for j in J) not in W for J,_,W,_,_ in kit(h))
  counts['removed_old_witness_rot_reflect']+=1
 else:assert R[k,m]=='survives'
for (k,m),s in R.items():
 if s=='survives':continue
 G=tuple(map(int,B[k]))
 # Change cut origin by one then independently reflect all cuts; test the same marked run.
 H=G[1:]+G[:1];i=(m-1)%15
 K,P=prepare(H);a,*_=scope(H,K,P,i);assert a!='survives'
 H=G[::-1];i=14-m
 K,P=prepare(H);b,*_=scope(H,K,P,i);assert b!='survives'
 n+=1
print('status and local option totals',sorted(counts.items()))
print('by 12 span',sorted(by.items()))
print('local options by 12 span',sorted(options.items()))
print('example rejected old vector',(ms.get('example')))
print('rejected scopes independently rotated and reflected',n)
