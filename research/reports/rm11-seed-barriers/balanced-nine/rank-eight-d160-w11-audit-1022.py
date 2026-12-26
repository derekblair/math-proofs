#!/usr/bin/env python3
import hashlib,re,sys
from collections import Counter
from pathlib import Path
D=Path(sys.argv[1])
t=Counter();missing=Counter();live=[]
for m in (10,11):
  for l in (D/f's{m}.manifest').read_text().splitlines():
    a=list(map(int,l.split()));assert a[0]==m
    m,k,w,x,y=a[:5]
    i=m-8;e=a[3:3+i];s=a[3+i:]
    tag='-'.join(map(str,a));p=D/(tag+'.out')
    if not p.is_file():
      missing[m,k]+=1;continue
    h=p.read_text()
    assert f'total=11 size={m} k={k} e1={x} e2={y} signs={s[0]},{s[1]} weight={w} ' in h
    assert f'e3={e[2] if m==11 else 0} e4=0\n' in h
    cs=re.findall(r'^p=(\d+) budget=(\d+) means=(\d+)$',h,re.M)
    assert [int(j) for j,_,_ in cs]==list(range(1+(k<11)))
    if any(int(v) for _,_,v in cs):
      live.append(tag)
      print('SURVIVING RELAXATION',tag,cs)
      continue
    assert not re.search(r'^live ',h,re.M)
    t[m,k]+=1
    print('terminal',tag,cs,hashlib.sha256(p.read_bytes()).hexdigest())
print('verified groups',sorted(t.items()),'total',sum(t.values()))
print('not terminal',sorted(missing.items()),'total',sum(missing.values()))
print('surviving relaxations',live)
