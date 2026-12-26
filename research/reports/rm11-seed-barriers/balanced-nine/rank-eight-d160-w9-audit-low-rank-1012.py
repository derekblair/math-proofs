#!/usr/bin/env python3
import hashlib,re,sys
from pathlib import Path
D=Path(sys.argv[1]);O=Path(sys.argv[2]);Q=Path(sys.argv[3]);K=Path(sys.argv[4]).read_text().splitlines()
def status(s,rank,k,e,weight,budget):
 x,y,z,t=e
 assert f'total=9 size=12 k={k} e1={x} e2={y} ' in s and f'weight={weight} ' in s
 assert f'e3={z} e4={t}\n' in s and f'low-rank={rank} ' in s
 assert re.findall(r'^p=0 budget=(\d+) means=(\d+)$',s,re.M)==[(str(budget),'0')]
 assert not re.search(r'^live',s,re.M)
def audited(D,I):
 assert not list(D.glob('*.part')) and not list(D.glob('*.status')) and not list(D.glob('*.stderr'))
 assert {p.stem for p in D.glob('*.out')}==set(I)
schema={
 '4-E9-3':(4,3,(9,14,57,119),75,128),
 '5-E9-3':(5,3,(9,14,57,119),75,128),
 '4-E9-5':(4,5,(9,14,57,119),75,9892),
 '5-E9-5':(5,5,(9,14,57,119),75,9892),
 '5-E15-5':(5,5,(15,28,51,83),69,300),
 '4-E23-5':(4,5,(23,94,111,113),75,338),
 '5-E23-5':(5,5,(23,94,111,113),75,338)}
checked=[]
audited(D,schema)
for l,args in schema.items():
 p=D/f'{l}.out';s=p.read_text();status(s,*args)
 assert 'flat-index=-1\n' in s
 print('noncommon',l,re.findall(r'support-lanes=(\d+) phase-reject=(\d+)',s))
 checked.append(p)
assert len(K)==len(set(K))==27
assert sorted(tuple(map(int,s.split())) for s in (O/'manifest').read_text().splitlines())==[(r,k) for r in (4,5) for k in range(1,28)]
audited(O,[f'{r}-{k}' for r in (4,5) for k in range(1,28)])
for r in (4,5):
 for k,key in enumerate(K,1):
  p=O/f'{r}-{k}.out';s=p.read_text();status(s,r,4,(57,86,115,124),78,1)
  assert re.findall(r'^FILTERED p=0 (.*)$',s,re.M)==[key]
  assert 'support-lanes=155 phase-reject=0 flat-index=-1\n' in s
  checked.append(p)
 print('common rank',r,'terminal 27/27, each with 155 support flats')
assert sorted(tuple(map(int,s.split())) for s in (Q/'manifest').read_text().splitlines())==[(k,j) for k in (25,26,27) for j in range(155)]
audited(Q,[f'{k}-{i}' for k in (25,26,27) for i in range(155)])
for k in (25,26,27):
 for j in range(155):
  p=Q/f'{k}-{j}.out';s=p.read_text();status(s,5,4,(57,86,115,124),78,1)
  assert re.findall(r'^FILTERED p=0 (.*)$',s,re.M)==[K[k-1]]
  assert f'support-lanes=1 phase-reject=0 flat-index={j}\n' in s
  checked.append(p)
print('redundant last three rank-five keys: 465/465 flat shards terminal')
for p in checked:print(p,hashlib.sha256(p.read_bytes()).hexdigest())
