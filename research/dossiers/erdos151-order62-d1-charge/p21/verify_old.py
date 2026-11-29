"""Run the published P21 old-unmark physical-support projection (stdlib + C++17)."""
import hashlib, io, json, subprocess, sys, tarfile, tempfile
from pathlib import Path

here=Path(__file__).resolve().parent
root=here.parent if len(sys.argv)<2 else Path(sys.argv[1]).resolve()
sys.path.insert(0,str(root/'i103-prune'/'fixed'))
sys.path.append(str(root/'fixed'))
from cert_model import opts
links=tuple(tuple(tuple(e) for e in E) for E in json.loads((root/'local-data.json').read_bytes())['marked8'])
assert {sum(u in e for e in E) for E in links for u in range(8)}=={2,3,4}
assert [max(b for _,b in opts(links,d)) for d in (2,3,4)]==[3,1,0]
assert all(0 not in m for d in (3,4) for m,b in opts(links,d))
assert all(m.count(0)<=1 for m,b in opts(links,2))
blob=b''.join((root/'multi-loss'/f'many-loss-replay.tar.gz.part{i}').read_bytes() for i in range(4))
assert hashlib.sha256(blob).hexdigest()=='e164adfb60381351e054dfc24f3f920760f179ef1a40328d66367a41b246d74a'
with tempfile.TemporaryDirectory() as work:
    work=Path(work)
    with tarfile.open(fileobj=io.BytesIO(blob),mode='r:gz') as t:
        for f in ('top23_shapes.py','old21_all_shapes.py'):
            (work/f).write_bytes(t.extractfile('replay/'+f).read())
    subprocess.run(['c++','-O3','-std=c++17',str(here/'project_old.cpp'),'-o',str(work/'project')],check=True)
    generator=(here/'project_old.py').read_text()
    payload=subprocess.run([sys.executable,'-c',generator,str(root)],cwd=work,check=True,capture_output=True).stdout
    assert payload.splitlines()[0]==b'12 24281'
    output=subprocess.run([str(work/'project')],input=payload,check=True,capture_output=True).stdout
    assert output==(here/'old-counts.txt').read_bytes()
    B={int(w.split()[0]):int(w.split()[-1]) for w in output.decode().splitlines()}
    assert sorted(k for k,v in B.items() if not v)==[1,11,16,38]
    print('Exact P21 old-unmark projection:',sorted(B.items()),flush=True)
