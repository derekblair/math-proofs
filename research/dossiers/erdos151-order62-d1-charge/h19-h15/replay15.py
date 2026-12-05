"""Regenerate exact positive-RUP refutations for every anchored H15 case."""
from verify_projection15 import obligations
from high19_rootswap_encoder import enc
from check_rup import check
from pathlib import Path
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from tempfile import TemporaryDirectory
import base64,gzip,hashlib,json,subprocess

def run(item):
    key,(r,d,s),cad,entry=item
    F,*_=enc(r,d,15,s)
    with TemporaryDirectory() as tmp:
        cnf=Path(tmp)/'x.cnf'; trace=cnf.with_suffix('.lrat')
        F.save(cnf)
        with cnf.open('rb') as x:sha=hashlib.file_digest(x,'sha256').hexdigest()
        dims=[F.n,len(F.cl)]
        p=subprocess.run([cad,'--quiet','--lrat','--no-binary','--plain',str(cnf),str(trace)],
            capture_output=True,text=True,timeout=180)
        assert p.returncode==20,(key,p.returncode,p.stderr)
        n=check(cnf,trace)
        assert n>0
        if entry is not None: assert [dims,sha,n]==entry,(key,'manifest mismatch',dims,sha,n)
        return key,dims,sha,n

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--cadical',default='cadical');p.add_argument('--jobs',type=int,default=3)
    p.add_argument('--only');p.add_argument('--generate-manifest',action='store_true')
    a=p.parse_args()
    assert subprocess.check_output([a.cadical,'--version'],text=True).strip()=='2.1.2'
    Q=obligations()
    M=None
    if not a.generate_manifest:
        here=Path(__file__).resolve().parent
        payload=gzip.decompress(base64.b64decode((here/'manifest.json.gz.base64').read_bytes()))
        assert hashlib.sha256(payload).hexdigest()==(here/'manifest.sha256').read_text().strip()
        M=json.loads(payload)
    assert M is None or M.keys()==Q.keys()
    W=[(k,v,a.cadical,None if M is None else M[k]) for k,v in Q.items() if a.only is None or a.only==k]
    assert W
    with ProcessPoolExecutor(max_workers=a.jobs) as e:
        for x in e.map(run,W):print(json.dumps(x),flush=True)
