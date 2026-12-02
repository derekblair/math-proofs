from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from subprocess import run
from ast import literal_eval
import sys
def launch(p):
 target=p.with_name(p.name.replace('in.','out.'))
 tmp=target.with_suffix(target.suffix+'.part')
 if not target.exists():
  with p.open() as I,tmp.open('w') as O:run([sys.executable,'cover_peel2_native.py'],stdin=I,stdout=O,check=True)
  tmp.rename(target)
 A=[tuple(map(int,r.split())) for r in p.read_text().splitlines()]
 R=[r for r in target.read_text().splitlines() if not r.startswith('SURVIVES ')]
 assert [literal_eval(r.rsplit(' ',3)[0]) for r in R]==A
 print(p.name,len(R),sum(' True ' in r for r in R),flush=True)
with ThreadPoolExecutor(3) as E:
 list(E.map(launch,sorted(Path('peel2_shards').glob('in.*'))))
