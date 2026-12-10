from pathlib import Path
from subprocess import run
from concurrent.futures import ThreadPoolExecutor
import re
def verify(r):
 q,w,variable=r.split()
 s=q.split(',');s[s.index(variable)]='-'+variable
 def check(exe):
  y=run([exe,*s],capture_output=True,text=True,check=True,timeout=130).stdout
  z=re.search(r'passes leaves (\d+) mass (\d+) threshold (\d+) combined bound (\d+)',y)
  assert z
  table=re.findall(r'^([0-9]+) ([0-9]+)$',y,re.M)
  assert len(table)==19
  return z.groups()[1:], table
 a=check('./one');b=check('./one_literal');assert a==b
 return q,w,variable,*a[0]
rows=Path('POSITIVE.tsv').read_text().splitlines()
with ThreadPoolExecutor(max_workers=6) as p:
 for r in p.map(verify,rows):print(*r,sep='\t',flush=True)
