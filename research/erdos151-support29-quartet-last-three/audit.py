import re,json
from pathlib import Path
W=Path('ROSTER.txt').read_text().split()
old=set(Path('PREVIOUS.log').read_text().split('Remaining: ')[1].strip().split(','))
assert len(old)==20 and W==sorted(set(W)) and set(W)<=old
base=json.loads(Path('BASE-REGISTER.json').read_text()); new=json.loads(Path('SHAPES-QPATH.json').read_text())
five={'','1:0','1:0,1:0','2:1','3:2'}
d=lambda s:sum(int(v.split(':')[1]) for v in s.split(',') if v)
assert set(base)==set(new)==set(W)
totals=[0,0]; peak=[0,0];raw=0;seeds=0
for w in W:
 allowed=lambda s:d(s)<=3 if (w[1:3]=='33' or w[3:5]=='33') else s in five
 assert new[w]==[s for s in base[w] if allowed(s)]
 t=Path(f'WORD-{w}.log').read_text()
 assert t.strip().endswith('PASS scoped packet and typed completion replay 9-9-10-10\nCOLD_COMPLETE '+w)
 a=re.findall(rf'^9-9-10-10 statuses {w} packet mode ([01]) raw (\d+) (.+) unique (\d+) sha256 ([a-f0-9]{{64}})$',t,re.M)
 assert len(a)==2 and a[0][1:]==a[1][1:]
 raw+=int(a[0][1]);seeds+=int(a[0][3])
 for p in [0,1]:
  R=re.findall(rf'^9-9-10-10 statuses {w} completion mode {p} (\{{.*\}})$',t,re.M)
  assert len(R)==1
  s=json.loads(R[0])
  assert not s['cap'] and not s['whole']
  assert f'Fano flag positive signed typed-completion passes mode {p}' in t
  totals[p]+=s['nodes']
  peak[p]=max(peak[p],s['max'])
print(f'{len(W)} more exact exclusions; union {953+len(W)}/973; {20-len(W)} left')
print('raw per mode',raw,'unique signed seed sum',seeds,'completion searches',totals,'max depth',peak)
print('Remaining:',','.join(sorted(old-set(W))))
