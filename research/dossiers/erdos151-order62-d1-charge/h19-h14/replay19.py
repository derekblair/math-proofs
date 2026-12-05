"""Regenerate independently checked H14 certificates."""
from pathlib import Path
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from tempfile import TemporaryDirectory
import hashlib,json,subprocess
from cases19 import encoding
from verify_projection19 import obligations
from check_rup import check

def run(item):
    key,case,entry,cad,hash_only=item
    F=encoding(*case)
    with TemporaryDirectory() as d:
        x=Path(d)/'x.cnf';z=x.with_suffix('.lrat');F.save(x)
        with x.open('rb') as f:sha=hashlib.file_digest(f,'sha256').hexdigest()
        assert sha==entry[0],(key,'CNF mismatch',sha)
        if hash_only:return key,sha
        p=subprocess.run([cad,'--quiet','--lrat','--no-binary','--plain',str(x),str(z)],capture_output=True,text=True)
        assert p.returncode==20,(key,p.stderr)
        n=check(x,z)
        assert n>0
        return key,sha,n

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--cadical',default='cadical')
    p.add_argument('--jobs',type=int,default=3)
    p.add_argument('--only')
    p.add_argument('--hash-only',action='store_true')
    a=p.parse_args()
    if not a.hash_only:
        assert subprocess.check_output([a.cadical,'--version'],text=True).strip()=='2.1.2'
    M=json.loads(Path(__file__).with_name('manifest.json').read_bytes())
    Q=obligations();assert Q.keys()==M.keys() and all(v[1]>0 for v in M.values())
    work=[(k,c,M[k],a.cadical,a.hash_only) for k,c in Q.items() if a.only is None or k==a.only]
    assert work
    with ProcessPoolExecutor(max_workers=a.jobs) as e:
        for x in e.map(run,work):print(json.dumps(x),flush=True)
