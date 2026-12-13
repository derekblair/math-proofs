from ast import literal_eval
from collections import Counter
from pathlib import Path
lines=Path('PURE79-P37-MEDIUM-SCOUT.log').read_text().splitlines()
N=Counter();P=Counter()
for l in lines[:-1]:
 p,w=literal_eval(l.replace(') {','), {'))
 g=lambda k:w.get(k,0)
 u=2*g('000')+g('001')-2*(g('012')+g('022'))
 assert u>=1
 m=4*g('002')+2*g('112')+g('122')
 if u>m:
  N['forced_no_full']+=1
  P[p]+=1
 else:N['not_forced']+=1
print(dict(N))
print(sorted(P.items()))
