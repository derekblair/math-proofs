from pathlib import Path
from subprocess import run
from concurrent.futures import ThreadPoolExecutor
import re
def verify(line):
 q,w,yes,selected,*_=line.split()
 s=q.split(',');a,b=selected.split(',');s.remove(a);s.remove(b);assert yes=='yes'
 def check(exe):
  y=run([exe,a,b,*s],capture_output=True,text=True,check=True,timeout=180).stdout
  z=re.search(r'passes leaves (\d+) mass (\d+) combined bound (\d+)',y)
  assert z
  tab=re.findall(r'^([0-9]+) ([0-9]+)$',y,re.M)
  assert len(tab)==19
  return z.groups()[1:],tab
 x=check('./pair'); y=check('./pair_literal');assert x==y
 return q,w,selected,*x[0]
with ThreadPoolExecutor(max_workers=5) as p:
 for r in p.map(verify,Path('POSITIVE.tsv').read_text().splitlines()):print(*r,sep='\t',flush=True)
