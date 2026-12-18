from importlib.machinery import SourceFileLoader
from pathlib import Path
from collections import Counter
F=SourceFileLoader('w',str(Path(__file__).with_name('weighted-urm-clique-replay.py'))).load_module()
# Load fallback constructor only, without repeating its main scan.
src=Path(__file__).with_name('weighted-urm-clique-fallback-replay.py').read_text()
exec(src.split('full=top_inputs=checks=0')[0])
checks=0
for sizes in ((1,1),(1,2),(2,2),(2,3),(1,1,1),(1,1,2)):
 for fb in (False,True) if len(sizes)==2 and sum(sizes)<=3 else (False,):
  data=(list(F.all_inputs(sizes)))
  pairs=tuple(data[0])
  if fb:
   T,X,Y,G,P,Fall=con(sizes,data[0]);N=len(X)+len(T)
  else:
   T,X,Y,G,P=F.structure(sizes,data[0]);N=len(X)
  Ms=[M for M in F.all_matchings(G,N) if F.unique(G,M)]
  for E in data:
   if fb: _,_,_,_,P,_=con(sizes,E)
   else:_,_,_,_,P=F.structure(sizes,E)
   expected=len(F.cliques(sizes,E))+fb
   q=len(T)
   scores=Counter(4*sum(e in P for e in M)+sum(e not in P for e in M) for M in Ms)
   assert max(scores)<=4*q and scores[4*q]==expected,(sizes,E,fb,scores)
   checks+=1
print(checks,'literal strict-positive {1,4} threshold counts including six full fallback cases')
