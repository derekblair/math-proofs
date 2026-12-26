from collections import Counter
from itertools import combinations,permutations
from pathlib import Path
import argparse,json
p=argparse.ArgumentParser()
p.add_argument('row',type=int);p.add_argument('--plane',type=int,nargs=2)
a=p.parse_args()
row=a.row
u,A,N,Z,c=Path('rank7-short-orbits.log').read_text().splitlines()[row].split()
A,N,Z=map(lambda x:int(x,16),(A,N,Z))
def dot(x,y):return (x&y).bit_count()&1
def image(m,B):
 r=0
 for i,v in enumerate(B):
  if m>>i&1:r^=v
 return r
def span(B):return {image(m,B) for m in range(1<<len(B))}
def bm(s):return sum(1<<x for x in s)
def points(m):return {i for i in range(32) if m>>i&1}
def norm(s):return min((bm(x^h for x in s),h) for h in range(32))
def params(a,b):
 B=[a,b];sp={0,a,b,a^b}
 for i in range(7):
  if 1<<i not in sp:B.append(1<<i);sp|={x^(1<<i) for x in sp}
 assert len(B)==7
 slots=[set() for _ in range(4)]
 for y in range(128):
  if Z>>y&1:
   nxt=sum(dot(y,v)<<j for j,v in enumerate(B));slots[nxt&3].add(nxt>>2)
 n=[norm(s) for s in slots]
 w=[len(s) for s in slots]
 if not all(w):return
 # Penalize a very large exact spectrum bank before prioritizing equal classes.
 score=(max(w)>12,len({m for m,h in n}),sum(1<<s for s in w),max(w),a,b)
 return score,B,n
planes=[tuple(a.plane)] if a.plane else [(i,j) for i,j in combinations(range(1,128),2) if i^j>j]
score,B,n=min(v for (i,j) in planes if (v:=params(i,j)) is not None)
masks=[m for m,h in n]; shifts=[h for m,h in n]
short=[i for i in range(128) if A>>image(i,B)&1]
assert len(short)==10
omega=0
for j in shifts:omega^=j
aval=[abs(sum(1-2*dot(x>>2,y) for x in short)) for y in range(32)]
targets=list(map(points,masks))
def basis_for(s):
 o=min(s);B=[]
 for x in sorted(s):
  if x^o not in span(B):B.append(x^o)
 return o,B
possible=sorted(set(masks),key=lambda m:m.bit_count())
possibly_full=[m for m in possible if len(basis_for(points(m))[1])==5]
acts={tuple(range(32)):tuple(0 for _ in masks)}
if possibly_full and possibly_full[0].bit_count()<=12:
 template=points(possibly_full[0]);o,V=basis_for(template)
 inv={image(m,V):m for m in range(32)}
 S=[inv[x^o] for x in template]
 for b,*other in permutations(template,6):
  VV=[x^b for x in other]
  if len(span(VV))!=32:continue
  if {b^image(k,VV) for k in S}!=template:continue
  M=[image(inv[y],VV) for y in range(32)]
  if any(aval[M[y]]!=aval[y] for y in range(32)):continue
  choices=[tuple(v for v in range(32) if {M[x]^v for x in set0}==set0) for set0 in targets]
  if any(not c for c in choices):continue
  theta=omega^M[omega]
  pair={a^b:(a,b) for a in choices[0] for b in choices[1]}
  witness=next(((u,v,*pair[theta^u^v]) for u in choices[2] for v in choices[3] if theta^u^v in pair),None)
  if witness is None:continue
  p,q,r,s=witness
  site=tuple(sum(dot(x,M[1<<j])<<j for j in range(5)) for x in range(32))
  acts[site]=(r,s,p,q)
group=sorted(acts)
assert group[0]==tuple(range(32))
name=f'generic-{row}'
Path(name+'.cfg').write_text(' '.join(f'{m:x}' for m in masks)+'\n'+' '.join(map(str,shifts))+'\n'+' '.join(map(str,short))+'\n'+str(len(group))+'\n'+''.join(' '.join(map(str,p))+'\n' for p in group))
Path(name+'.json').write_text(json.dumps(dict(row=row,weight=int(u),basis=B,short=short,shortSigns=[int(bool(N>>image(i,B)&1)) for i in short],masks=masks,shifts=shifts,actions=len(group),score=score),indent=2)+'\n')
print(name,'weight',u,'basis',B,'targets',[m.bit_count() for m in masks],'groups',len(set(masks)),'symmetries',len(group))
