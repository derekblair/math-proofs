from pathlib import Path
from hashlib import sha256
from io import BytesIO
import base64,gzip,json,subprocess,sys,tarfile,tempfile
from cert_model import fixed,ineq,check

def main(base, charts):
 here=Path(__file__).resolve().parent
 sys.path.insert(0,str(here.parent))
 from replay import Atlas
 data=json.loads((base/'local-data.json').read_bytes())
 Atlas(data['marked8'])
 arc=b''.join((base/'multi-loss'/f'many-loss-replay.tar.gz.part{i}').read_bytes() for i in range(4))
 assert sha256(arc).hexdigest()=='e164adfb60381351e054dfc24f3f920760f179ef1a40328d66367a41b246d74a'
 with tarfile.open(fileobj=BytesIO(arc),mode='r:gz') as t:
  shapes=json.load(t.extractfile('replay/ghost22-pseudo-loss2-shapes.json'))
 C=data['charts'];ids=(41,47,52);Z=[f'{len(C)} {len(ids)}']
 for i,S in sorted(C.items(),key=lambda kv:int(kv[0])):
  Z.append(' '.join(map(str,[i,*S])))
 for i in ids:
  z,s,loss,target,E=shapes[i]
  assert (z,s,loss,target,len(E))==(0,0,2,-1,22)
  Z.append(' '.join(map(str,[i,len(E),*[x for e in E for x in e]])))
 with tempfile.TemporaryDirectory() as tmp:
  exe=Path(tmp)/'project'
  subprocess.run(['c++','-O2','-std=c++17',str(here/'project.cpp'),'-o',str(exe)],check=True)
  for c in charts:
   z=subprocess.run([exe,str(c)],input='\n'.join(Z)+'\n',text=True,capture_output=True,check=True).stdout
   Q=sorted(set(l for l in z.splitlines() if l.startswith('R ')))
   obj=json.loads(gzip.decompress((here/f'bank-{c}.gz').read_bytes()))
   assert sha256(('\n'.join(Q)+'\n').encode()).hexdigest()==obj['input_sha256']
   assert len(Q)==len(obj['rays'])
   for row,ray in zip(Q,obj['rays']):
    _,shape,ix,v,*d=row.split()
    assert int(ix)==c and int(shape) in ids
    assert check(ineq(fixed(C[ix],list(map(int,d)),int(v),data['marked8'])),ray),row
   print(c,len(Q),'exact rational contradictions')

if __name__=='__main__':
 h=Path(__file__).resolve()
 base=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else h.parents[2]
 charts=list(map(int,sys.argv[2:])) if len(sys.argv)>2 else sorted(int(p.name.split('-')[1].split('.')[0]) for p in h.parent.glob('bank-*.gz'))
 assert charts
 main(base,charts)
