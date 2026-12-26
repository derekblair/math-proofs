from pathlib import Path
from collections import defaultdict
import re
root=Path('.')
sel=set(map(int,(root/'GLOBAL-COMBINED-KEYS.txt').read_text().split()))
ref=dict(tuple(map(int,l.split())) for l in (root/'GLOBAL-COUNTS.txt').read_text().splitlines())
A=[]
A.extend((24,lo,hi,'neutral-key24',f'{lo}-{hi}') for lo,hi in (tuple(map(int,l.split())) for l in (root/'KEY24.roster').read_text().splitlines()))
for roster,dirname in [('KEY-FOLLOW.roster','neutral-keys'),('KEY-GLOBAL-DUAL.roster','neutral-global')]:
 for k,lo,hi in (tuple(map(int,l.split())) for l in (root/roster).read_text().splitlines()):
  A.append((k,lo,hi,dirname,f'{k}-{lo}-{hi}'))
by=defaultdict(list)
for k,lo,hi,d,prefix in A:
 by[k].append((lo,hi,d,prefix))
assert set(by)==sel and len(sel)==17
all_pairs=0;all_ranges=0;complete=set()
for k in sorted(by):
 ranges=sorted(by[k])
 assert ranges[0][0]==0 and ranges[-1][1]==42382
 assert all(lo<hi and (i==0 or ranges[i-1][1]==lo) for i,(lo,hi,_,_) in enumerate(ranges))
 count=0; pending=0; survivors=0
 for lo,hi,d,prefix in ranges:
  log=root/d/(prefix+'.log')
  m=re.fullmatch(fr'key {k} range {lo} {hi} pairs (\d+) six (\d+) residual (\d+) digest \d+',log.read_text().strip()) if log.exists() else None
  if not m:
   pending+=1
   continue
  p,s,r=map(int,m.groups())
  f=root/d/(prefix+'.surv')
  assert p==s+r and len(f.read_text().splitlines())==r
  count+=p
  survivors+=r
 if pending:
  print(k,'INCOMPLETE',pending,'of',len(ranges),'ranges pending; observed explicit residuals',survivors)
 elif survivors:
  assert count==ref[k]
  print(k,'RESIDUALS',survivors,'of',count)
 else:
  assert count==ref[k]
  complete.add(k)
  all_pairs+=count
  all_ranges+=len(ranges)
  print(k,'VERIFIED',len(ranges),'ranges',count,'ordered pairs each with literal neutral six')
assert complete<=sel
print('VERIFIED',len(complete),'of',len(sel),'selected key streams,',all_pairs,'pairs,',all_ranges,'ranges')
raise SystemExit(0 if complete==sel else 2)
