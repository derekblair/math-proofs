import os,re,sys,time,subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,as_completed
ref=Path('REPLAY.log').read_text().splitlines()
groups={}
for line in ref:
 m=re.match(r'^mask (\d+) ',line)
 if m:groups.setdefault(int(m[1]),[]).append(line)
assert len(groups)==27 and 1884 in groups
def clean_env(**fields):
 env=os.environ.copy()
 for key in ('ONE','NOGEN','NOREC','MASK','SKIP'):
  env.pop(key,None)
 env.update(R9='0',**fields)
 return env
def run(i,rows):
 t=time.monotonic()
 p=subprocess.run(['node','control.js'],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,check=True,env=clean_env(MASK=str(i)))
 ll=p.stdout.splitlines()
 assert [line for line in ll if line.startswith('mask ')]==rows,(i,ll)
 assert [line for line in ll if line.startswith('Fano flag')]==Path('FANO.log').read_text().splitlines(),i
 assert ll[-1]=='PASS six degree-nine scoped bridge projection r=0',i
 return i,round(time.monotonic()-t,3)
with ThreadPoolExecutor(max_workers=int(sys.argv[1])) as ex:
 fs=[ex.submit(run,i,groups[i]) for i in [1884]+[j for j in groups if j!=1884]]
 for f in as_completed(fs):print('VERIFIED MASK',*f.result(),flush=True)
r=subprocess.run(['node','roster.js'],input=Path('REPLAY.log').read_text(),capture_output=True,check=True,text=True,env=clean_env())
assert r.stdout==Path('ROSTER.log').read_text()
s=subprocess.run(['node','skeletons.js'],capture_output=True,text=True,check=True,env=clean_env())
assert s.stdout==Path('SKELETON.log').read_text()
t=subprocess.run(['node','control.js'],capture_output=True,text=True,check=True,env=clean_env(MASK='-1'))
assert [p for p in t.stdout.splitlines() if p.startswith('Fano flag')]==Path('FANO.log').read_text().splitlines()
print('ROOT COLD VERIFIED 27 MASKS, BOTH COMPLETIONS, ROSTER, SKELETONS AND BOTH FANO',flush=True)
