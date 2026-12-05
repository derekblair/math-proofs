import re,json
from pathlib import Path
W=set('000030 002300 003030 200030 202300 300000'.split())
old=set(Path('PREVIOUS.log').read_text().split('Remaining: ')[1].strip().split(','))
assert len(old)==26 and W<=old
base=json.loads(Path('BASE-REGISTER.json').read_text()); new=json.loads(Path('SHAPES-QPATH.json').read_text())
five={'','1:0','1:0,1:0','2:1','3:2'}
assert set(base)==set(new)==W
for w in W:
 assert w[1:3]!='33' and w[3:5]!='33'
 assert new[w]==[s for s in base[w] if s in five]
totals=[0,0];n=[0,0];raw=0
for w in sorted(W):
 s=Path(f'WORD-{w}.log').read_text()
 assert s.strip().endswith('PASS scoped packet and typed completion replay 9-9-10-10\nCOLD_COMPLETE '+w)
 a=re.findall(rf'^9-9-10-10 statuses {w} packet mode ([01]) raw (\d+) (.+) unique (\d+) sha256 ([a-f0-9]{{64}})$',s,re.M)
 assert len(a)==2 and a[0][1:]==a[1][1:]
 raw+=int(a[0][1])
 for p in [0,1]:
  R=re.findall(rf'^9-9-10-10 statuses {w} completion mode {p} (\{{.*\}})$',s,re.M)
  assert len(R)==1
  stat=json.loads(R[0])
  assert not stat['cap'] and not stat['whole']
  assert f'Fano flag positive signed typed-completion passes mode {p}' in s
  totals[p]+=stat['nodes']
  n[p]=max(n[p],stat['max'])
print('six more exact exclusions; union 953/973; 20 left')
print('raw per mode',raw,'completion nodes',totals,'max depth',n)
print('Remaining:',','.join(sorted(old-W)))
