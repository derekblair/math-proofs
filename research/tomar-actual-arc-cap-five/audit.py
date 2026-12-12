from pathlib import Path
from collections import Counter
G={'a6-orbit-patterns':(8,2341699,166656,1),'a6-patterns':(8,13336552,1017856,2),
   'split-patterns':(30,5359696,404224,1),'FAST-MIX.log':(1,12327319,404224,1)}
for kind,(e,n,l,k) in G.items():
 D=Counter();N=L=0
 P=Path(kind)
 F=sorted(P.glob('*.log'))if P.is_dir()else [P]
 assert len(F)==e
 for f in F:
  text=f.read_text().splitlines()
  assert text[-1].startswith('DONE ')
  if kind.startswith('a6'):
   expected=27 if kind=='a6-orbit-patterns' else 348
   assert [q for q in text if q.startswith('PATTERNS ')]==[f'PATTERNS {expected}']
  _,nd,le,*terms=text[-1].split();N+=int(nd);L+=int(le)
  for x in terms:
   a,b=map(int,x.split(':'));D[a]+=b
 assert (N,L,D[13])==(n,l,k) and sum(D.values())==L
 assert not any(j>13 for j in D)
 print(kind,len(F),N,L,sorted(D.items()))
