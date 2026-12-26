from concurrent.futures import ThreadPoolExecutor,as_completed
from pathlib import Path
import os,re,sys,subprocess
src=Path('REPLAY.log').read_text().splitlines()
M={}
for s in src:
 q=re.match(r'mask (\d+) ',s)
 if q:M.setdefault(q[1],[]).append(s)
assert len(M)==30
common=[s for s in src if not s.startswith('mask ')]
tail=Path('cold');tail.mkdir(exist_ok=True)
base={k:v for k,v in os.environ.items() if k not in ('ONE','NOGEN','NOREC','MASK','SKIP')}
def one(key):
 p=tail/(key+'.log')
 if p.exists():got=p.read_text()
 else:got=subprocess.check_output(['node','control.js'],env={**base,'R9':'2','MASK':key},text=True)
 lines=got.splitlines()
 assert [l for l in lines if l.startswith('mask ')]==M[key],key
 assert [l for l in lines if not l.startswith('mask ')]==common,key
 if not p.exists():p.write_text(got)
 return key
with ThreadPoolExecutor(max_workers=int(sys.argv[1]) if len(sys.argv)>1 else 3) as pool:
 futures=[pool.submit(one,k) for k in M]
 for i,f in enumerate(as_completed(futures),1):print(i,f.result(),flush=True)
print('Independent cold replay of all 30 masks, both packet and completion modes, including Fano controls.')
