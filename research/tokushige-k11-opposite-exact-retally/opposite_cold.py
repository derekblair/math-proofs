from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from subprocess import run
import re
def f(l):
 q,w,yes,t,_,M,B,k,_=l.split();assert yes=="yes"
 s=q.split(',');ps=t.split(',')
 for z in ps:s.remove(z)
 def check(exe):
  z=run([exe,'4',*ps,*s],capture_output=True,text=True,check=True,timeout=360).stdout
  m=re.search(r'passes leaves (\d+) mass (\d+) combined bound (\d+)',z)
  assert m and m[2]==M and m[3]==B
  a=re.findall(r'^(\d+) (\d+)$',z,re.M)
  assert len(a)==19
  return a
 assert check('./opposite_prune')==check('./opposite_literal')
 return q,w,t,M,B,k
with ThreadPoolExecutor(max_workers=4) as p:
 for a in p.map(f,Path('OPPOSITE-POSITIVE.tsv').read_text().splitlines()):print(*a,sep='\t',flush=True)
