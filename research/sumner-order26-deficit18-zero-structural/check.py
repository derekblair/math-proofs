from math import comb
from pathlib import Path
import json
def E(a,m):
 x=[1]
 for j in range(1,m+1):
  n=sum(sum(d*a[d] for d in range(1,k+1) if k%d==0)*x[j-k] for k in range(1,j+1))
  assert n%j==0
  x.append(n//j)
 return x[-1]
root=[0,1]
for j in range(2,17):root.append(E([2*x for x in root],j-1))
raw=E(root,16)
r=json.loads(Path('GROUPS-H7.json').read_text())
w=[json.loads(l) for l in Path('GROUPS-H7.ndjson').read_text().splitlines()]
p=int(r['passed']); m=int(r['miss']); assert sum(int(a['w']) for a in w)==m
assert (raw,raw-p-m,p,m,int(r['frames']),len(w))==(5609297942,2367792584,622385260,2619120098,225789,1378)
assert sum(int(s['mw']) for s in r['stat'].values())==m
for j in (2,3):
 lower=[]
 for ell in range(1,16):
  A=7*ell-comb(ell,2); S=49-ell-A//ell
  assert S>=34
  lower.append(S-A//j)
 assert min(lower)=={2:24,3:28}[j]

r=json.loads(Path('VISIBLE-QUEUE4-AFTER-H7.log').read_text().splitlines()[-1])
assert (r['basis'],r['rows'],r['full'])==('afterH7',1009,2345701684)
assert r['perShape']=={'1+15 hidden':[12,212837537,189831198],
 '1+15 visible':[243,148361483,126099646],
 '16 hidden':[14,1089285523,747452966], '16 visible':[740,895217141,577162250]}

cut=r['accepted']; assert r['queue']==108218391
assert r['qBreak']=={'1+15:0':4456340,'1+15:1':1586995,'16:0':79485900,'16:1':22689156}
assert cut==1748764451 and m-cut==870355647 and raw-m+cut==4738942295
for M in range(26,49):
 assert (76-M+3)//4 >=7
 if M<=47:
  assert (120-2*M+2)//3>=8 and (72-M+2)//3>=9
for M in (46,47):
 assert (M-22+2)//3>=8
print('ORDER26-D18-ZERO-WIDTH7-PARTIAL-V4-PASS',raw,raw-m+cut,m-cut)
