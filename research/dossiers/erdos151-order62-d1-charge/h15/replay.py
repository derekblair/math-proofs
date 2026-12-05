"""Verify/generate all 42 anchored residual proofs (Python stdlib + CaDiCaL)."""
from argparse import ArgumentParser
from tempfile import TemporaryDirectory
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import gzip, hashlib, json, shutil, subprocess, sys
from check_rup import check
from encoding import encoding, hall, positive
from data import D

M=json.loads((D/'proofs.json').read_bytes())

def key_data(rec):
    (row,deficits,z),_=rec
    for first in (9,10) if z==9 else (9,):
        other=10 if first==9 else 11
        key=f'{row}-{"".join(map(str,deficits))}-{z}-{first}'
        yield key,(row,deficits,z,(first,other))

def run(args):
    key,case,m,cad,bank=args
    mode,old_sha=m[:2]
    F={'short':lambda *c:encoding(*c)[0],
       'hall':lambda *c:hall(*c)[0],
       'positive':positive}[mode](*case)
    with TemporaryDirectory() as d:
        cnf=Path(d)/'x.cnf'; lrat=Path(d)/'x.lrat';F.save(cnf)
        sha=hashlib.file_digest(cnf.open('rb'),'sha256').hexdigest()
        if len(m)==3:assert sha==m[2],(key,'different CNF')
        if bank:
            p=(bank/f'h15-rup-{mode}'/(key+'.lrat.gz'))
            assert hashlib.file_digest(p.open('rb'),'sha256').hexdigest()==old_sha,key
            with gzip.open(p,'rb') as src,lrat.open('wb') as dst:shutil.copyfileobj(src,dst)
        else:
            r=subprocess.run([str(cad),'--quiet','--lrat','--no-binary','--plain',str(cnf),str(lrat)],
                             stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
            assert r.returncode==20,(key,r.returncode,r.stderr)
        n=check(cnf,lrat)
        return key,mode,sha,n

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--cadical',default='cadical')
    p.add_argument('--proof-dir',type=Path,help='verify an archived proof corpus instead of generating')
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--only',default=None)
    a=p.parse_args()
    if not a.proof_dir:
        assert subprocess.check_output([a.cadical,'--version'],text=True).strip()=='2.1.2'
    R=dict(x for rec in json.loads((D/'orbit-coverage.json').read_bytes()) for x in key_data(rec))
    assert len(R)==42 and R.keys()==M.keys()
    work=[(k,R[k],M[k],a.cadical,a.proof_dir) for k in sorted(R) if a.only is None or k==a.only]
    assert work and 1<=a.jobs<=4
    with ProcessPoolExecutor(max_workers=a.jobs) as pool:
        for key,mode,sha,n in pool.map(run,work):
            print(key,mode,sha,n,flush=True)
