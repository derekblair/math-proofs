from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
from ast import literal_eval
import sys
from scout3 import D

def anchors(S):
 L=S[-1];g={L-v for v in S}
 return ([2] if 1 in g else [])+[j for j in range(5,L) if j-1 in g and j-2 in g and not D(j) and not D(j+1)]
def launch(p):
 T=p.with_name(p.name.replace('in.','out.')); W=T.with_suffix(T.suffix+'.part')
 if not T.exists():
  with p.open() as I,W.open('w') as O:run([sys.executable,'cover_high_fast.py'],stdin=I,stdout=O,check=True)
  W.rename(T)
 A=[tuple(map(int,r.split())) for r in p.read_text().splitlines()]
 R=[r for r in T.read_text().splitlines() if not r.startswith('SURVIVES ')]
 got=[]
 for r in R:
  S,j,power,result,states=r.rsplit(' ',4);got.append((literal_eval(S),int(j)))
 assert got==[(S,j) for S in A for j in anchors(S)]
 return p.name,len(A),len(R),sum(' True ' in r for r in R)
with ThreadPoolExecutor(3) as E:
 for a in E.map(launch,sorted(Path('fast_shards').glob('in.*'))):print(*a,flush=True)
