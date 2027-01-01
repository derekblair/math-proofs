from concurrent.futures import ThreadPoolExecutor,as_completed
from pathlib import Path
import os,re,sys,subprocess
src=Path('REPLAY.log').read_text().splitlines()
M={}
for s in src:
 q=re.search(r' statuses ([01]{10}) ',s)
 if q:M.setdefault(q[1],[]).append(s)
assert len(M)==35
common=[s for s in src if ' statuses ' not in s]
tail=Path('cold');tail.mkdir(exist_ok=True)
base={k:v for k,v in os.environ.items() if k not in ('MODES','NOCOMPLETE','STATUS','SKIP')}
def one(key):
 p=tail/(key+'.log')
 if p.exists():got=p.read_text()
 else:got=subprocess.check_output(['node','control.js'],env={**base,'STATUS':key},text=True)
 lines=got.splitlines()
 assert [l for l in lines if ' statuses ' in l]==M[key],key
 assert [l for l in lines if ' statuses ' not in l]==common,key
 if not p.exists():p.write_text(got)
 return key
with ThreadPoolExecutor(max_workers=int(sys.argv[1]) if len(sys.argv)>1 else 4) as pool:
 futures=[pool.submit(one,k) for k in M]
 for i,f in enumerate(as_completed(futures),1):print(i,f.result(),flush=True)
print('Independent cold replay of all 35 masks, both packet and completion modes, including Fano controls.')
