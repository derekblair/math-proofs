"""Solver-free histogram screen for fourteen-defect rank-six lifts."""
from pathlib import Path
from itertools import combinations_with_replacement
from collections import Counter
from tempfile import TemporaryDirectory
from subprocess import run,check_output
import json
root=Path(__file__).resolve().parent
source=root/'rank-six-m14-lift.cpp'
def model(r):
 mult,m,rk,h,w,*D=r
 dic=dict(zip(D[::2],D[1::2]))
 z=2*(h-101)//3
 assert 101+3*z//2==h
 t=z+2*w
 rhs=(64,8*w,64*w,m,8*t,64*(z+4*w),64*(z+w),*dic.values())
 mat=set()
 for s in range(-w,w+1,2):
    for samples in combinations_with_replacement((-6,2,10,18),4):
        n=Counter(abs(x-3*s) for x in samples)
        if any(x not in dic or k>dic[x] for x,k in n.items()):continue
        a=sum(samples)//4
        assert sum(samples)==4*a
        mat.add((1,s,s*s,sum(v in (2,10) for v in samples),a,a*a,(a-3*s)**2,*(n[x] for x in dic)))
 return sorted(mat),rhs

C=set()
for wt,budget in ((128,36),(144,48)):
 for t in range(6 if wt==128 else 4,budget-14+1,2):
  if (t+14)%4:continue
  for w in range(t//2+1):
   z=t-2*w
   if (z+w)*14<64:continue
   h=101+3*z//2
   for r in (7,8):
    if r==7 and (w<8 or w%2 or (z+w)%2):continue
    C.add((14,r,h,w))
x=source.read_text().split('const int cases[][4]=',1)[1].split(';',1)[0]
assert {tuple(t) for t in json.loads(x.replace('{','[').replace('}',']'))}==C
with TemporaryDirectory() as td:
    exe=str(Path(td)/'bank')
    run(['c++','-O3','-std=c++20',str(source),'-o',exe],check=True)
    output=[row for rr in (7,8) for row in check_output([exe,'14',str(rr)],text=True).splitlines()]
lines=[list(map(int,t.split()[1:])) for t in output if t.startswith('hist ')]
certs=json.loads((root/'rank-six-m14-root-moment-certs.json').read_text())
assert len(lines)==len(certs)==63
count=0
for row,cert in zip(lines,certs):
    if cert is None:
        assert row==[257,14,8,128,8,0,98,4,8,12,120,16,6,24,24]
        continue
    W,b=model(row)
    assert len(cert)==len(b)
    assert all(sum(p*q for p,q in zip(x,cert))>=0 for x in W)
    assert sum(p*q for p,q in zip(b,cert))<0
    count+=1
targets=[tuple(map(int,s.split()[1:])) for s in output if s.startswith('target ')]
assert len(targets)==257 and count==62
print('Exact separators:',count,'| Remaining histograms: 1 | Centered lifts:',len(targets))

with TemporaryDirectory() as td:
    exe=str(Path(td)/'phases')
    run(['c++','-O3','-std=c++20',str(root/'rank-six-m14-lift-phases.cpp'),'-o',exe],check=True)
    data=''.join(' '.join(map(str,x))+'\n' for x in targets)
    output=check_output([exe],input=data,text=True)
    print(output,end='')
