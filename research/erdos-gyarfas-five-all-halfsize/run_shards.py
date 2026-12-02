from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from subprocess import run
from os import environ
from ast import literal_eval
import sys

S=Path('EXACT_INPUT.txt').read_text().splitlines()
assert len(S)==1024
S=sorted(S,key=lambda r:(int(r.split()[3]),tuple(map(int,r.split()[:3]))))
W=Path('shards');W.mkdir(exist_ok=True)
def same(inc,out):
    keep=[r for r in out.splitlines() if not r.startswith('SURVIVES ')]
    expected=[tuple(map(int,r.split()[:4])) for r in inc.splitlines()]
    return len(keep)==len(expected) and all(r.split()[-2] in ('True','False') for r in keep) and [literal_eval(r.rsplit(' ',2)[0]) for r in keep]==expected
def shard(i):
    name=W/f'{i:03}'
    inc='\n'.join(S[i*16:i*16+16])+'\n'
    c=name.with_suffix('.in'); l=name.with_suffix('.log'); t=name.with_suffix('.part'); e=name.with_suffix('.err')
    if c.exists():assert c.read_text()==inc
    else:c.write_text(inc)
    if l.exists() and same(inc,l.read_text()):return (i,'reused',len(inc.splitlines()))
    with c.open() as fi, t.open('w') as fo,e.open('w') as fe:
        run([sys.executable,environ.get('EG_COVER_ENGINE','cover4rings_fast.py')],stdin=fi,stdout=fo,stderr=fe,check=True)
    got=t.read_text()
    assert same(inc,got), name
    t.rename(l)
    return (i,'complete',len(inc.splitlines()))
if __name__=='__main__':
    A=range((len(S)+15)//16)
    with ThreadPoolExecutor(max_workers=int(sys.argv[1]) if len(sys.argv)>1 else 3) as E:
        F=[E.submit(shard,i) for i in A]
        for f in as_completed(F):print(*f.result(),flush=True)
