from collections import Counter
import json
from pathlib import Path
load=lambda p:[json.loads(x) for x in Path(p).read_text().splitlines()]
rows=sorted(load('GROUPS-H7.ndjson'),key=lambda x:-int(x['w']))
window={}
for j in range(4):
 for x in load(f'GROUPS-H8-{j}.ndjson')[:-1]:
  i=x['index'];assert i%4==j and i not in window
  assert all(rows[i][key]==x[key] for key in ('sh','p','w'))
  window[i]=x['result']
assert len(window)==len(rows)==1378
source={a['index']:a['accepted']+a['queue'] for a in load('VISIBLE-QUEUE4-AFTER-H8.log')[:-1]}
head={a['index']:a['closed'] for a in load('HEADPAIR-D18-AFTER-H8.ndjson')}
assert not set(source)&set(head)
def old(b,L):
 if b<=2:return b
 if L==2:return b+int(b in (3,5,7))
 if L==3 and b>=5:return b+1
 return min(31 if b==16 else 2*b-2,3*(b+L)//2-2)
def interval_cap(x,refine):
 b,l,s,P=x
 if b<=2 or not refine:return b+s
 m=b-1-sum(a[0] for a in P)
 assert 0<=m
 DD=list(range(1,min(2,m)+1)) if m else [0]
 AA=[l+int(d+len(P)==1) for d in DD if old(b,l+int(d+len(P)==1))==b+s]
 assert AA,(x,m,DD)
 return min(b+s,3*(b+max(AA))//2-3)
def queue(P,refine):
 w=0;need=0
 A=[(b,c-b) for x in P for b,c in [(x[0],interval_cap(x,refine))]]+[(1,0)]
 for b,s in sorted(A,key=lambda a:-a[1]):
  w+=b;need=max(need,w+s)
 assert w==17
 return need,len(A)
open0=0; totals={False:Counter(),True:Counter()}; rem={False:Counter(),True:Counter()}; records=[]
for i,r in enumerate(rows):
 if window[i]!='open':continue
 w=int(r['w'])-source.get(i,0)-head.get(i,0)
 assert w>=0
 open0+=w
 for t in (False,True):
  a,g=queue(r['p'],t)
  if a<=24+g:
   totals[t][r['sh']]+=w
   if t and w:records.append(dict(index=i,shape=r['sh'],beta=a,g=g,weight=w))
  else:rem[t][r['sh']]+=w
assert open0==793791200
for r in records:print(json.dumps(r,sort_keys=True))
for t in (False,True):
 a=totals[t]; rr=rem[t]
 gain=sum(a.values()); left=sum(rr.values())
 assert gain+left==open0
 print(json.dumps(dict(kind='summary',refined=t,gain=gain,open=left,groups=dict(a),remaining=dict(rr)),sort_keys=True))
