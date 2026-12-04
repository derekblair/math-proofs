from pathlib import Path
from subprocess import run
from concurrent.futures import ThreadPoolExecutor
import re
from fractions import Fraction
def verify(l):
 q,w,ok,sel,leaves,pm,pb,limit,pending=l.split()
 assert ok=='yes'
 s=q.split(','); p=sel.split(',')
 for a in p:s.remove(a)
 def check(exe):
  z=run([exe,*p,*s],capture_output=True,text=True,check=True,timeout=420).stdout
  m=re.search(r'passes leaves (\d+) mass (\d+) combined bound (\d+)',z)
  assert m
  tab=tuple(re.findall(r'^([0-9]+) ([0-9]+)$',z,re.M))
  assert len(tab)==19
  return m.groups()[1:],tab
 x=check('./twopair');y=check('./twopair_literal')
 assert x==y and x[0]==(pm,pb)
 assert int(9*Fraction(int(pb),int(pm)))+1==int(limit)
 return q,w,sel,pm,pb,limit
with ThreadPoolExecutor(max_workers=3) as e:
 for x in e.map(verify,[l for l in Path('FIRST-TWO.log').read_text().splitlines() if l.split()[2]=='yes']):
  print(*x,sep='\t',flush=True)
