#!/usr/bin/env python3
"""Strictly audit all advertised rank-six normal lanes."""
import hashlib,re,sys
from pathlib import Path

def audited(log,key,n):
 s=log.read_text()
 assert re.findall(r'^FILTERED p=0 (.+)$',s,re.M)==[key]
 assert re.findall(r'^p=0 budget=(\d+) means=(\d+)$',s,re.M)==[('1','0')]
 assert re.findall(r'rank-six-normal=(\d+)$',s,re.M)==[str(n)]
 assert 'total=9 size=12 k=4 e1=57 e2=86 signs=1,1 weight=78' in s and 'e3=115 e4=124' in s
 assert not re.search(r'^live',s,re.M)
 return hashlib.sha256(log.read_bytes()).hexdigest()

D=Path(sys.argv[1]); keys=Path(sys.argv[2]).read_text().splitlines()
known=[tuple(map(int,l.split())) for l in (D/'manifest').read_text().splitlines()]
want=[]
assert len(keys)==27 and len(set(keys))==27
for k,l in enumerate(keys,1):
 X=list(map(int,l.split()))
 N=[n for n in range(1,128) if all(not ((x^X[0])&n).bit_count()%2 for x in X)]
 assert len(N)==31
 want.extend((k,n) for n in N)
assert want==known
assert not list(D.glob('*.part')) and not list(D.glob('*.status')) and not list(D.glob('*.stderr'))
assert {p.stem for p in D.glob('*.out')}=={f'{k}-{n}' for k,n in want}
for k,n in want:
 digest=audited(D/f'{k}-{n}.out',keys[k-1],n)
 print(k,n,'budget=1','means=0',digest)
print('all 837 full normal lanes terminal, zero means')
if len(sys.argv)>3:
 B,C=map(Path,sys.argv[3:])
 lanes=[(2,b,B/f'27-117-{b}.out') for b in (1,2,3)]+[(4,b,C/f'{b}.out') for b in (0,4,8,12)]
 assert all(sum(i%(1<<n)==b for n,b,_ in lanes)==1 for i in range(16))
 for n,b,f in lanes:
  print('redundant split audit',27,117,n,b,audited(f,keys[-1],117))
