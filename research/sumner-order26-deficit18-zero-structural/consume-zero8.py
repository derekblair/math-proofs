from pathlib import Path
import json,subprocess,sys
a=sorted([json.loads(l) for l in Path('GROUPS-H7.ndjson').read_text().splitlines()],key=lambda v:-int(v['w']))
S={}; passed=opened=ct=0
files=[f'GROUPS-H8-{j}.ndjson' for j in range(4)]
for j,f in enumerate(files):
 R=[json.loads(l) for l in Path(f).read_text().splitlines()]
 p=o=checks=0
 for r in R[:-1]:
  i=r['index'];assert i%4==j and i not in S
  assert {k:r[k] for k in ('sh','p','w')}==a[i]
  S[i]=r
  if r['result']=='pass':
   p+=int(r['w']);checks+=r['models']
   assert r['models']==25096 and r['L']+r['R']+r['h']==49 and r['h']==8
  else: assert r['result']=='open';o+=int(r['w'])
 k=R[-1]; assert (k['n'],k['count'],k['pass'],k['miss'],k['checks'],k['shard'],k['total'])==(26,len(R)-1,str(p),str(o),checks,j,4)
 passed+=p;opened+=o;ct+=checks
assert set(S)==set(range(len(a)))
assert passed+opened==2619120098
z=subprocess.run([sys.executable,'classify-visible-queue4.py',*files],stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True,check=True).stdout
Path('VISIBLE-QUEUE4-AFTER-H8.log').write_text(z)
w=json.loads(z.splitlines()[-1]); assert w['basis']=='afterH8'
hp=[]
if '--headpair' in sys.argv:
 z=subprocess.check_output([sys.executable,'headpair-d18.py','.','HEADPAIR-D18-AFTER-H8.ndjson'],text=True)
 Path('HEADPAIR-D18-AFTER-H8.log').write_text(z)
 hp=[json.loads(x) for x in Path('HEADPAIR-D18-AFTER-H8.ndjson').read_text().splitlines()]
 assert all(r['shape'] not in ('1+15','16') for r in hp)
 sub=sum(r['closed'] for r in hp)
else:sub=0
done=5609297942-opened+w['accepted']+sub
print('D18-WIDTH8',passed,opened,len(S),ct)
print('D18-VISIBLE-AND-QUEUE-AFTER-H8',w)
print('D18-HEADPAIR',sub,len(hp))
print('D18-ZERO-ACTUAL-LEDGER',5609297942,done,5609297942-done)
