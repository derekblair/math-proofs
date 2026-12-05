from corners import *
from itertools import combinations
def checked(PA,fs):
 idx=sorted(PA);C=dict(zip(idx,fs));j=[i for i in idx if (i+1)%5 in C]
 opts={i:[(a,b) for a,b,_,_ in explore.meeting(C[i],C[(i+1)%5],x[(i+1)%5],x[i],x[(i+2)%5])] for i in j}
 for tt in product(*(opts[i] for i in j)):
  sh=dict(zip(j,tt))
  priv={i:diff(F,(x[i],x[(i+1)%5])+((sh[(i-1)%5][1],) if (i-1)%5 in sh else ())+((sh[i][0],) if i in sh else ())) for i,F in C.items()}
  if any(v is None for v in priv.values()):continue
  for ss in product((False,True),repeat=len(idx)):
   Q={i for i,s in zip(idx,ss) if s}
   bd=tuple(t for i in Q for t in priv[i])
   bd+=tuple(x[i] for i in range(5) if not (i in Q and (i-1)%5 in Q))
   for i,(a,b) in sh.items():
    if i in Q and (i+1)%5 in Q:bd+=(third(a,b),)
    elif i in Q:bd+=(a,)
    elif (i+1)%5 in Q:bd+=(b,)
   if not ok(bd):break
  else:yield sh
from selector import allowed
for case in combinations((0,2,3,4),3):
 opts=[tuple(F for F in face_edge(P[1],x[i],x[(i+1)%5],x[i],x[(i+1)%5],high=9) if len(F)!=5 and not allowed(F)) for i in case]
 n=sum(next(checked(case,fs),None) is not None for fs in product(*opts))
 assert n==0,(case,n)
 print('three ineligible neighbors',case,'survivors',n)
