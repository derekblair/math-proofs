import json,hashlib
from collections import Counter
from functools import cache
@cache
def word(t):return '('+''.join(z+word(w) for z,w in t)+')'
def key(t):return tuple(sorted(t,key=lambda x:x[0]+word(x[1])))
@cache
def rooted(b):
 if b==1:return ((),)
 D=[(s,z,t) for s in range(1,b) for t in rooted(s) for z in ('+','-')]
 def walk(left,start,current):
  if not left:
   yield key(current);return
  for i in range(start,len(D)):
   s,z,t=D[i]
   if s>left:break
   yield from walk(left-s,i,current+((z,t),))
 out=tuple(walk(b-1,0,()))
 assert len(out)==len(set(out))==[0,1,2,7,26,107,458,2058,9498,44947][b],b
 return out
def fmt(x):return json.dumps(x,separators=(',',':'),ensure_ascii=True)
@cache
def info(t):
 C=tuple((d,*info(u)) for d,u in t)
 b=1+sum(u[1] for u in C); l=sum(u[2] for u in C) or 1
 L=l+(len(t)==1)
 cap=b if b<=2 else b+(b in (3,5,7)) if L==2 else b+1 if L==3 and b>=5 else min(2*b-2,(3*(b+L))//2-2)
 pos=[u[4] for u in C if u[0]=='+']
 k=fmt([b,l,cap-b,[json.loads(w) for w in sorted(pos)]])
 return b,l,cap-b,k
def fits(J):
 unused=sum(k for k,z in J)
 for k,z in sorted(J,key=lambda x:-x[1]):
  unused-=k
  if z>2*unused:return False
 return True
def arms(t,d,O):
 P=[u for z,u in t if z=='+']
 J=[(info(u)[0],2*info(u)[2]-d) for u in P]
 if fits(O+J):return True
 return any(arms(u,d+1,O+J[:i]+J[i+1:]) for i,u in enumerate(P))
P={b:{s:[] for s in range(b-1)} for b in (7,9)}
for b,T in P.items():
 for p in rooted(b):T[info(p)[2]].append(p)
@cache
def failures(b,own,other):
 return Counter(info(t)[3] for t in P[b][own] if not arms(t,1,[(1,0),(16-b,2*other)]))
rows=[]
raw=center=residual=0
for a,T7 in P[7].items():
 for b,T9 in P[9].items():
  c=len(T7)*len(T9);raw+=c
  if fits([(1,0),(7,2*a),(9,2*b)]):center+=c;continue
  if not c:continue
  for k,w in failures(7,a,b).items():
   for l,z in failures(9,b,a).items():
    residual+=w*z
    rows.append('['+k+','+l+',"'+str(w*z)+'"]')
assert (raw,center,residual,len(rows))==(92500926,58205400,17820404,76048)
rows.sort()
assert len(set(rows))==len(rows)
h=hashlib.sha256()
for r in rows:h.update((r+'\n').encode())
assert h.hexdigest()=='d8ed74422b66c4e604e8c189acbaab4b3ee810297ebe71c4de1e539a27edafc8'
print(raw,center,residual,len(rows),h.hexdigest())
print('MIXED-7-9-INDEPENDENT-LITERAL-ROSTER-PASS')
