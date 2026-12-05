#!/usr/bin/env python3
"""Check exact tail decomposition after the public/analytic scopes, and close only proved median families."""
import json
from collections import Counter
from pathlib import Path
import re
KEYS=('accepted','queue','extra','longgain','original4','weak2','chain34','fork2')
def load(f):
 return [json.loads(x) for x in Path(f).read_text().splitlines()]
def done(name):
 Q={x['index']:x for x in load('QUEUE-FULL17.log') if 'index' in x}
 H=load('GROUPS-H7.ndjson')
 L=[x for n in range(4) for x in load(f'GROUPS-H8-{n}.ndjson') if 'index' in x]
 P={x['index']:x for x in L}
 assert len(P)==len(L)==len(H)
 R=load(name); assert R[-1]['type']=='summary'
 expected={'fork':16981374,'b2+':15695758,'b2-':6274531,'terminal-outleaf':16981374,'r14-leaf-in':6274531,'r14-leaf-out':15695758,
 'r13-q-two-out':3697953,'r13-q-unary':3697953,'r14-x-q-out':3775657,'r14-x-q-in':1631905,'r14-x-chain':3775657,'r13-inner-in':1591781,'r13-outer-in':1378277,'r13-outer-out':3328473,'r13-b2+':3328473,'r13-b2-':1378277,
 'q-three-single':3775657,'q-b2-leaf':3775657,'q-b3-star':3775657,'q-b3-path':3328473,'r-two-single':3775657,'r-b2+':3775657,'r-b2-':1631905,
 'hot-r13-mixed':1591781,'path-x-k4':837118,'path-x-k7':8483,'path-x-k8':1714,'path-x-k9':320,'r12A':808602,'r12B':808602,'r12C':808602,'r12D':808602,'r12E':687066}
 assert R[-1]['gainHeads']==expected
 assert sum(list(expected.values())[-10:])==6360890
 seen=set(); profile=Counter(); part=Counter(); proof=Counter(); valid9=set()
 for line in Path('FINAL-SCAFFOLDS.log').read_text().splitlines():
  if line.startswith('16['):
   s,c=line.split(None,1)
   assert c=='bad9=0 extended=0 bad10=0'
   valid9.add(s)
 assert len(valid9)==7
 def sig(B):
  return str(B[0])+('['+','.join(sig(x) for x in B[-1])+']' if B[-1] else '')
 def shape(B):
  return (B[0],B[1],B[2],tuple(sorted(map(shape,B[-1]))))
 for x in R[:-1]:
  i=x['index'];assert i not in seen and P[i]['result']=='open';seen.add(i)
  if x['shape']!='16' or i in Q:continue
  u=x['weight']-sum(x[k] for k in KEYS); assert u>=0
  if not u:continue
  B=shape(next(v for v in P[i]['p'] if v[0]==16))
  F=B;k=1;t=h=0
  while F[-1]:
   cs=[v for v in F[-1] if v[0]>1];assert len(cs)==1
   t+=sum(v[0]==1 for v in F[-1])
   hidden=F[0]-1-sum(v[0] for v in F[-1]);assert hidden in (0,1)
   h+=hidden;F=cs[0];k+=1
  J=F[0]-1
  assert J+k+t+h==16
  s=sig(B)
  if J==9:
   assert h==0 and s in valid9
   kind='exact-suffix'
  elif h==0 and (J,t) in [(7,1),(8,1),(8,2)]:
   assert k>=1
   kind='rooted-outtree'
  else:
   assert (J,k,t,h)==(8,7,0,1)
   kind='one-inward-leaf'
  profile[(s,J,k,t,h,kind)]+=u;part[(J,k,t,h)]+=u;proof[kind]+=u
 assert {s for s,J,k,t,h,kind in profile if kind=='exact-suffix'}==valid9
 assert len(profile)==27
 assert proof=={'exact-suffix':245154,'rooted-outtree':57640,'one-inward-leaf':20972}
 assert sum(proof.values())==323766
 for (s,J,k,t,h,kind),u in sorted(profile.items(),key=lambda item:(-item[1],item[0])):
  print(json.dumps(dict(signature=s,J=J,k=k,outsideLeaves=t,inwardSpare=h,method=kind,weighted=u),sort_keys=True))
 print(json.dumps(dict(beforeLate=6684656,lateGain=6360890,beforeFinal=323766,final=dict(proof),remaining=0),sort_keys=True))
if __name__=='__main__':done('LATE-AFTER-H8.log')
