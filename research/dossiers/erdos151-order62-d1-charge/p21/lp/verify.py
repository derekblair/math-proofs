"""Fresh P21 old-unmark fixed LP certificate replay, standard library only."""
from pathlib import Path
from hashlib import sha256
from io import BytesIO
import json,sys,tarfile,tempfile,subprocess
here=Path(__file__).resolve().parent
root=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else here.parents[1]
sys.path[:0]=[str(root/'i103-prune'/'fixed'),str(root/'fixed')]
from cert_model import ineq,check
from verify_bank import decode
from model import fixed21
data=json.loads((root/'local-data.json').read_bytes())
arc=b''.join((root/'multi-loss'/f'many-loss-replay.tar.gz.part{i}').read_bytes() for i in range(4))
assert sha256(arc).hexdigest()=='e164adfb60381351e054dfc24f3f920760f179ef1a40328d66367a41b246d74a'
charts=list(map(int,sys.argv[2:])) if len(sys.argv)>2 else sorted({int(x.name.split('-')[1].split('.')[0]) for x in here.glob('bank-*.xz.part*')})
assert charts
with tempfile.TemporaryDirectory() as w:
 w=Path(w)
 (w/'p21/lp').mkdir(parents=True)
 (w/'local-data.json').write_bytes((root/'local-data.json').read_bytes())
 with tarfile.open(fileobj=BytesIO(arc),mode='r:gz') as t:
  for f in ('top23_shapes.py','old21_all_shapes.py'):
   (w/f).write_bytes(t.extractfile('replay/'+f).read())
 make=(here.parent/'project_old.py').read_text()
 payload=subprocess.run([sys.executable,'-c',make,str(root)],cwd=w,check=True,capture_output=True).stdout
 assert payload.splitlines()[0]==b'12 24281'
 exe=w/'project'
 subprocess.run(['c++','-O3','-std=c++17',str(here/'emit_old.cpp'),'-o',str(exe)],check=True)
 for c in charts:
  Z=subprocess.run([str(exe),str(c)],input=payload,capture_output=True,check=True).stdout
  subprocess.run([sys.executable,str(here/'orbit.py'),'--stdin'],input=Z,cwd=w,check=True,capture_output=True)
  J=(w/f'p21/lp/old-{c}.json').read_bytes()
  rows=json.loads(J)
  digest,rays=decode(here,c)
  assert sha256(J).hexdigest()==digest and len(rows)==len(rays)
  for (h,t,*E), ray in zip(rows,rays):
   assert check(ineq(fixed21(data['charts'][str(c)],E,h,t,data['marked8'])),ray),(c,h,t,E)
  print(c,len(rows),'exact P21 fixed-stock contradictions',flush=True)
