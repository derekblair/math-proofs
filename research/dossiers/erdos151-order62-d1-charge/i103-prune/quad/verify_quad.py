from pathlib import Path
from hashlib import sha256
from io import BytesIO
from itertools import combinations
import json,sys,tarfile,tempfile,subprocess

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'fixed'))
sys.path.insert(0,str(here.parent))
from verify_bank import decode
from cert_model import check,ineq
from quad_model import opts,fixed104

def capacity(links):
 rows=[]
 for d in range(2,5):
  T=opts(links,d)
  rows.append([max((x for m,x,q in T if (q.bit_count() if q>=0 else -1)==k),default=-1) for k in range(-1,5)])
 assert rows==[[3,3,3,2,-1,-1],[1,-1,2,2,0,-1],[0,-1,-1,0,-1,-1]]
 kinds=[]
 for i,E in enumerate(links):
  if i==3:continue
  N=[{b if a==u else a for a,b in E if u in (a,b)} for u in range(8)]
  for r,A in enumerate(N):
   if len(A)!=3:continue
   F=set(range(8))-A-{r}
   assert all(N[z]&A for z in F)
   L={z for z in F if len(N[z]&A)==1}
   for q in L:
    if len(N[q]&L)>=2:kinds.append((i,r,q,tuple(sorted(N[q]&L))))
 assert kinds==[(5,0,1,(4,6)),(5,1,0,(3,7)),(5,6,7,(0,4)),(5,7,6,(1,3))]
 return rows

def main(base,charts):
 data=json.loads((base/'local-data.json').read_bytes())
 cap=capacity(data['marked8'])
 arc=b''.join((base/'multi-loss'/f'many-loss-replay.tar.gz.part{i}').read_bytes() for i in range(4))
 assert sha256(arc).hexdigest()=='e164adfb60381351e054dfc24f3f920760f179ef1a40328d66367a41b246d74a'
 with tarfile.open(fileobj=BytesIO(arc),mode='r:gz') as t:
  shapes=json.load(t.extractfile('replay/ghost22-pseudo-loss2-shapes.json'))
 O=data['charts'];ids=(41,47,52)
 Z=[' '.join(map(str,t)) for t in cap]+[f'{len(O)} {len(ids)}']
 for i,S in sorted(O.items(),key=lambda kv:int(kv[0])):Z.append(' '.join(map(str,[i,*S])))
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
   for l in z.splitlines():
    if not l.startswith('R '):
     v=l.split()
     assert len(v)==7 and int(v[5])==0, l  # no reliance on the optional half-discharge
   digest,rays=decode(here,c)
   assert sha256(('\n'.join(Q)+('\n' if Q else '')).encode()).hexdigest()==digest
   assert len(Q)==len(rays)
   for row,ray in zip(Q,rays):
    _,shape,ix,v,*d=row.split()
    assert int(ix)==c and int(shape) in ids and v=='0'
    assert check(ineq(fixed104(O[ix],list(map(int,d)),data['marked8'])),ray),row
   print(c,len(Q),'exact quadruple contradictions',flush=True)

if __name__=='__main__':
 h=Path(__file__).resolve()
 base=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else h.parents[2]
 charts=list(map(int,sys.argv[2:])) if len(sys.argv)>2 else sorted({int(p.name.split('-')[1].split('.')[0]) for p in here.glob('bank-*.xz.part*')})
 assert charts
 main(base,charts)
