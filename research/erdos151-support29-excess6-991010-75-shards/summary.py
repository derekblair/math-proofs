from pathlib import Path
import json,re
W=set(); totals=[0]*4; visits=[0,0]; largest=0
for i in range(4):
 s=Path(f'PACKET-GATE{i}.log').read_text()
 assert s.strip().endswith('PASS scoped packet and typed completion replay 9-9-10-10')
 assert 'Fano flag positive signed typed-completion passes mode 0' in s and 'Fano flag positive signed typed-completion passes mode 1' in s
 want=set(Path(f'STATUS-GATE{i}.csv').read_text().strip().split(','))
 assert not want&W;W|=want
 p={}
 for m in range(2): 
  rows=re.findall(rf'^9-9-10-10 statuses (\d+) packet mode {m} raw (\d+) .* unique (\d+) sha256 ([0-9a-f]{{64}})$',s,re.M)
  proj=re.findall(rf'^sketch (\d+) {m} \d+ (\d+)$',s,re.M)
  vals=[(w,json.loads(b)) for w,b in re.findall(rf'^9-9-10-10 statuses (\d+) completion mode {m} (\{{.*\}})$',s,re.M)]
  assert len(rows)==len(proj)==len(vals)==len(want)
  assert {w for w,*_ in rows}=={w for w,*_ in proj}=={w for w,*_ in vals}==want
  assert all(not z['cap'] and not z['whole'] for _,z in vals)
  visits[m]+=sum(z['nodes'] for _,z in vals)
  largest=max(largest,*(z['max'] for _,z in vals))
  p[m]=rows,proj
 assert p[0]==p[1]
 iso=re.findall(r'^9-9-10-10 statuses (\d+) fixed-exception signed-isomorphism reps (\d+)$',s,re.M)
 assert len(iso)==len(want) and {w for w,_ in iso}==want
 (rows,proj)=p[0]
 totals=[x+y for x,y in zip(totals,(sum(int(n) for w,n,u,h in rows),sum(int(n) for w,n in proj),sum(int(u) for w,n,u,h in rows),sum(int(n) for w,n in iso)))]
assert len(W)==75
print(json.dumps({'words':len(W),'raw_projects_signed_reps':totals,'visits':visits,'max':largest}))
