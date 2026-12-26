import argparse, concurrent.futures, json, os, pathlib, re, resource, subprocess, socket
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,default=1);p.add_argument('--memory-mib',type=int,required=True);args=p.parse_args()
host=socket.gethostname().split('.')[0].lower()
if host == 'bakkie':
 assert args.memory_mib == 49152
elif host == 'nibbles':
 assert args.memory_mib == 24576
elif host == 'dominic':
 with open('/proc/meminfo') as f:
  mem_kib = int(next(line.split()[1] for line in f if line.startswith('MemTotal:')))
 assert args.memory_mib >= (mem_kib + 2047) // 2048
else:
 raise SystemExit('Unknown authorized Lean host')
assert args.jobs in (1,2,3,4)
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
root=pathlib.Path(__file__).resolve().parent
subprocess.run(['sha256sum','-c','MANIFEST.sha256'],cwd=root,check=True,stdout=subprocess.DEVNULL)
lean=pathlib.Path.home()/'.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean'
version=subprocess.check_output([lean,'--version'],text=True)
assert '4.34.1' in version,version
cache=pathlib.Path(os.environ.get('LEAN_CACHE',str(pathlib.Path.home()/'lean-cache/mathlib-d13f23b7/packages')))
assert subprocess.check_output(['git','-C',str(cache/'mathlib'),'rev-parse','HEAD'],text=True).strip()=='d13f23b723b8a846827a245b89c10fc7d3f11612'
fresh=root/'fresh';fresh.mkdir(exist_ok=False)
env=dict(os.environ,LEAN_PATH=':'.join([str(fresh)]+[str(x) for x in sorted(cache.glob('*/.lake/build/lib/lean'))]))
info=json.loads((root/'modules.json').read_text()); remaining=list(info['order']); complete=set(); running={}
standard={'propext','Classical.choice','Quot.sound'}
def compile_one(n):
 f=root/'src'/f'{n}.lean';log=fresh/f'{n}.log'
 with log.open('wb') as out:
  subprocess.run([str(lean),'-t0','-M'+str(args.memory_mib),'-j1','-T0','-DwarningAsError=true','-o',str(fresh/f'{n}.olean'),f.name],cwd=root/'src',env=env,stdout=out,stderr=subprocess.STDOUT,check=True)
 s=log.read_text()
 assert not re.search(r'error:|warning:|sorryAx',s),n
 for l in s.splitlines():
  if 'depends on axioms:' in l: assert set(l.split('depends on axioms: ')[-1].strip('[]').split(', '))<=standard,(n,l)
 assert log.read_bytes()==(root/'author-logs'/log.name).read_bytes(),n
 return n,s.count('depends on axioms:')
audit=0
with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
 while remaining or running:
  while len(running)<args.jobs:
   ready=next((n for n in remaining if set(info['deps'][n])<=complete),None)
   if ready is None:break
   remaining.remove(ready);running[pool.submit(compile_one,ready)]=ready
  assert running
  done,_=concurrent.futures.wait(running,return_when=concurrent.futures.FIRST_COMPLETED)
  for f in done:
   n,a=f.result();complete.add(n);audit+=a;del running[f];print(n,'PASS',flush=True)
assert audit==info['audits']
print(f'PASS {len(complete)} modules / {audit} audits',flush=True)
