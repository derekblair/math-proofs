from concurrent.futures import ThreadPoolExecutor
from subprocess import run
from pathlib import Path
from time import perf_counter
import re
rows=[x.split('\t') for x in Path('USED-TAILS.tsv').read_text().splitlines()]
def fexe(exe,x):
    t=perf_counter()
    r=run(['./'+exe,*x.split(',')],capture_output=True,text=True,check=True,timeout=90)
    return tuple(map(int,re.search(r'passes leaves (\d+) mass (\d+) combined bound (\d+)',r.stdout).groups())),r.stdout.splitlines()[-19:],perf_counter()-t

def check(x):
    labels,mass,bad=x
    rs,rr,tr=fexe('reference',labels)
    sy,sr,ts=fexe('symmetry',labels)
    assert rs[1:]==sy[1:]==(int(mass),int(bad)), (labels,rs,sy)
    assert rr==sr, (labels,rr,sr)
    assert sy[0]<=rs[0],(labels,rs,sy)
    return labels,rs[0],sy[0],tr,ts
with ThreadPoolExecutor(max_workers=6) as p:
    nr=ns=0
    for l,a,b,tr,ts in p.map(check,rows):
        nr+=a;ns+=b
        print(l,a,b,f'{tr:.3f}',f'{ts:.3f}',flush=True)
print('passed',len(rows),'leaves reference',nr,'leaves symmetry',ns)
