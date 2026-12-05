from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from subprocess import run
import re,sys
def f(l):
 q,w,yes,t,_,M,B=l.split(); assert yes=='yes'
 s=q.split(','); parts=t.split(',')
 for p in parts:s.remove(p)
 def check(exe):
  z=run([exe,str(len(parts)),*parts,*s],capture_output=True,text=True,check=True,timeout=360).stdout
  m=re.search(r'passes leaves (\d+) mass (\d+) combined bound (\d+)',z)
  assert m and m[2]==M and m[3]==B
  a=re.findall(r'^(\d+) (\d+)$',z,re.M)
  assert len(a)==19
  return a
 assert check('./signed')==check('./signed_literal')
 return q,w,t,M,B
with ThreadPoolExecutor(max_workers=4) as p:
 for a in p.map(f,Path(sys.argv[1]).read_text().splitlines()):print(*a,sep='\t',flush=True)
