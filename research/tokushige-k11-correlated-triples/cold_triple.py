from pathlib import Path
from subprocess import run
from concurrent.futures import ThreadPoolExecutor
import re
def verify(line):
 q,w,yes,selected,*_=line.split()
 s=q.split(',');parts=selected.split(',');[s.remove(a) for a in parts];assert yes=='yes'
 def check(exe):
  y=run([exe,*parts,*s],capture_output=True,text=True,check=True,timeout=330).stdout
  z=re.search(r'passes leaves (\d+) mass (\d+) combined bound (\d+)',y)
  assert z
  tab=re.findall(r'^([0-9]+) ([0-9]+)$',y,re.M)
  assert len(tab)==19
  return z.groups()[1:],tab
 x=check('./triple'); y=check('./triple_literal');assert x==y
 return q,w,selected,*x[0]
with ThreadPoolExecutor(max_workers=5) as p:
 for r in p.map(verify,Path('TRIPLE-POSITIVE.tsv').read_text().splitlines()):print(*r,sep='\t',flush=True)
